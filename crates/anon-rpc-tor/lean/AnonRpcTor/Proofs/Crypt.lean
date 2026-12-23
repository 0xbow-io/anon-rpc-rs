/-
`crypt::Direction::set_digest`, `Direction::recognize`, `Tor1Layer::new` and `ClientCrypt`'s
`new`, `hops`, `has_virtual`, `next_hop`, `push` and `push_virtual` (`src/crypt.rs`) against tor-spec's tor1
relay cell crypto (`Spec.Crypt`), for every body and every state, over any hash function and any
keystream:

- `set_digest_spec`: `set_digest` is `Tor1.sealBody` on the direction's running digest: it zeroes
  `Recognized`, adds the body with a zero `Digest` field to the running digest and writes the
  digest's first four octets into the field. It never fails and keeps the cipher.
- `recognize_spec`: `recognize` is `Tor1.recognize`: a zero `Recognized` field and a match of
  the four `Digest` octets against the running digest of the body with that field zeroed; only a
  recognized body changes the running digest. It never fails and keeps the cipher.
- `recognize_set_digest`: the receiver of a body `set_digest` sealed, holding the sender's
  running digest, recognizes it with the sender's digest and ends with the sender's running digest.
- `tor1_layer_new_spec`: `Tor1Layer::new` is `Tor1.layerOf`, the KDF-RFC5869 split of the key
  material, under the hash `Sha1::new` starts and the keystream `Ctr<11>::new` starts for a key
  and an all-zero IV.
- `client_new_spec`, `hops_spec`, `next_hop_spec`, `push_spec`: a client starts with no hops, counts
  its tor1 and CGO layers and its virtual hop, and takes at most `HOPS_MAX` (8); a tor1 layer
  pushed leaves the CGO marks as they were, so its hop is a tor1 hop; each keeps `Wf`.
- `has_virtual_spec`, `push_virtual_spec`: the client holds an onion service's virtual hop apart
  from its tor1 layers, so the virtual hop is the last by construction: `push` refuses a tor1
  layer once it is set, and `push_virtual` refuses a second.

The hash state's model hashes the octets fed to it with the state's own function, and the cipher's
model carries its own keystream (`TypesExternal.lean`), so each theorem about every state holds
for every hash and every keystream. The layer loops of `ClientCrypt::encrypt` and `decrypt` use
iterators, which Aeneas does not extract: `Spec.Tor1.peel_wrap` proves their round trip on the
specification, and the package's parity vectors check the crate against it.
-/
import AnonRpcTor.Proofs.Octets
import AnonRpcTor.Spec.Crypt
import Ct.Proofs.Collections

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- A hash state as the specification's running digest. -/
def runningOf (s : sha1.Sha1) : Tor1.Running :=
  { hash := fun m => nats (s.hash m).val, msg := nats s.absorbed }

theorem fill_u8_eq (s : Slice Std.U8) (v : Std.U8) :
    core.slice.Slice.fill core.clone.CloneU8 s v =
      ok (Slice.from (List.replicate s.length v) (by simp)) := by
  apply eq_ok_of_spec
  have h := core.slice.Slice.fill.spec core.clone.CloneU8 s v (by simp)
  apply WP.spec_mono h
  intro s' ⟨_, h2⟩
  exact Slice.ext _ _ (by simp [h2])

@[simp] theorem take_four_length (a : Std.Array Std.U8 20#usize) : (a.val.take 4).length = 4 := by
  simp

theorem sub_9_5 : (9#usize - 5#usize : Result Std.Usize) = ok 4#usize := by
  apply eq_ok_of_spec
  apply WP.spec_mono (Usize.sub_spec (by simp))
  intro z ⟨h, _⟩
  exact UScalar.eq_of_val_eq (by simp [h])

theorem set_digest_spec (d : crypt.Direction) (body : Std.Array Std.U8 509#usize) :
    crypt.Direction.set_digest d body ⦃ r =>
      (nats r.1.val, nats r.2.2.val, runningOf r.2.1.digest) =
        Tor1.sealBody (runningOf d.digest) (nats body.val) ∧
      r.2.1.cipher = d.cipher ∧ r.2.1.digest.hash = d.digest.hash ⦄ := by
  have hl := body.property
  rcases hb : body.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
    ⟨x7, _ | ⟨x8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hb] at hl
  unfold crypt.Direction.set_digest
  simp only [lift, bind_ok, Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
    crypt.RECOGNIZED_START, crypt.RECOGNIZED_END, crypt.DIGEST_START, crypt.DIGEST_END]
  simp [fill_u8_eq, Array.to_slice, sha1.Sha1.update, sha1.Sha1.Insts.CoreCloneClone.clone,
    sha1.Sha1.finalize, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.Slice.copy_from_slice, hb, hl, List.setSlice!, List.slice, sub_9_5,
    Array.from_slice, Tor1.sealBody, runningOf, Slice.len, Tor1.Running.add, Tor1.Running.digest,
    Tor1.clearDigest, Tor1.clearRecognized, Tor1.withDigest]

theorem nats_inj {l m : List Std.U8} : nats l = nats m ↔ l = m :=
  (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

theorem u8_zero_iff (x : Std.U8) : x.val = 0 ↔ x = 0#u8 :=
  ⟨fun h => UScalar.eq_of_val_eq (by simp [h]), fun h => by simp [h]⟩

/-- ct-choice's `u8` difference is one this extraction's slice difference can rely on. -/
theorem u8_distinguishes : ct_choice.Distinguishes (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) :=
  fun a b => ct_choice.u8_ct_difference_spec a b

/-- The digest comparison: `claimed.ct_eq(computed).to_bool()` is slice equality. -/
theorem ct_eq_to_bool (a b : Slice Std.U8) :
    ∃ c, anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default
        (Slice.Insts.Ct_choiceTraitsCtEq U8.Insts.Ct_choiceTraitsCtEq) a b = ok c ∧
      ct_choice.choice.Choice.to_bool c = ok (decide (a = b)) := by
  have hd := ct_choice.slice_ct_difference_spec _ u8_distinguishes a b
  obtain ⟨d, hd1, hd2⟩ : ∃ d, _root_.ct_choice.Slice.Insts.Ct_choiceTraitsCtEq.ct_difference
      (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) a b = ok d ∧ ct_choice.Differs a b d := by
    revert hd
    cases _root_.ct_choice.Slice.Insts.Ct_choiceTraitsCtEq.ct_difference
      (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) a b <;> simp [WP.spec_ok, WP.spec_vis, WP.spec_div]
  have hz := ct_choice.from_zero_spec d
  obtain ⟨c, hc1, hc2⟩ : ∃ c, _root_.ct_choice.choice.Choice.from_zero d = ok c ∧
      ct_choice.IsChoice c (d.val == 0) := by
    revert hz
    cases _root_.ct_choice.choice.Choice.from_zero d <;> simp [WP.spec_ok, WP.spec_vis, WP.spec_div]
  refine ⟨c, ?_, ?_⟩
  · simp [anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default,
      Slice.Insts.Ct_choiceTraitsCtEq.ct_difference, hd1, hc1]
  · apply eq_ok_of_spec
    apply WP.spec_mono (ct_choice.to_bool_spec c _ hc2)
    intro r hr
    rw [hr]
    unfold ct_choice.Differs at hd2
    by_cases h : a = b <;> simp_all

@[simp] theorem ct_eq_bind {α : Type} (a b : Slice Std.U8) (f : Bool → Result α) :
    (do
      let c ← anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default
        (Slice.Insts.Ct_choiceTraitsCtEq U8.Insts.Ct_choiceTraitsCtEq) a b
      let r ← ct_choice.choice.Choice.to_bool c
      f r) = f (decide (a = b)) := by
  obtain ⟨c, h1, h2⟩ := ct_eq_to_bool a b
  simp [h1, h2]

theorem recognize_spec (d : crypt.Direction) (body : Std.Array Std.U8 509#usize) :
    crypt.Direction.recognize d body ⦃ r =>
      (r.1.map (fun t => nats t.val), runningOf r.2.digest) =
        Tor1.recognize (runningOf d.digest) (nats body.val) ∧
      r.2.cipher = d.cipher ∧ r.2.digest.hash = d.digest.hash ⦄ := by
  have hl := body.property
  rcases hb : body.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
    ⟨x7, _ | ⟨x8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hb] at hl
  unfold crypt.Direction.recognize
  simp [lift, Array.to_slice, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    crypt.RECOGNIZED_START, crypt.RECOGNIZED_END, crypt.DIGEST_START, crypt.DIGEST_END,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
    listEq, sha1.Sha1.update, sha1.Sha1.Insts.CoreCloneClone.clone, sha1.Sha1.finalize, hb, hl,
    List.slice, sub_9_5, Tor1.recognize, runningOf, Tor1.Running.add, Tor1.Running.digest,
    Tor1.clearDigest, Tor1.withDigest, Tor1.recognizedField, Tor1.digestField]
  have e3 : ∀ t : List Std.U8, [x5.val, x6.val, x7.val, x8.val] = List.take 4 (nats t) ↔
      [x5, x6, x7, x8] = List.take 4 t := by
    intro t
    rw [nats, ← List.map_take, show [x5.val, x6.val, x7.val, x8.val] = nats [x5, x6, x7, x8] from rfl,
      nats_inj]
  simp only [u8_zero_iff, e3, Slice.eq_iff, Slice.from_val]
  by_cases h1 : x1 = 0#u8 <;> by_cases h2 : x2 = 0#u8 <;> simp [h1, h2]
  split_ifs <;> simp

theorem exists_ok_of_spec {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ y => P y ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

theorem runningOf_wide (s : sha1.Sha1) : (runningOf s).Wide := by
  intro m
  simp [runningOf]

theorem sha1_ext {s t : sha1.Sha1} (hh : s.hash = t.hash) (ha : s.absorbed = t.absorbed) :
    s = t := by
  cases s; cases t; simp_all

/-- The round trip on the extracted code: the receiver of a body `set_digest` sealed, holding the
sender's running digest, recognizes it with the sender's digest and ends with the sender's running
digest. -/
theorem recognize_set_digest (d e : crypt.Direction) (body : Std.Array Std.U8 509#usize)
    (he : e.digest = d.digest) :
    ∃ tag d' sealed, crypt.Direction.set_digest d body = ok (tag, d', sealed) ∧
      crypt.Direction.recognize e sealed = ok (some tag, { e with digest := d'.digest }) ∧
      d'.cipher = d.cipher := by
  obtain ⟨⟨tag, d', sealed⟩, hs, hseal, hc, hh⟩ := exists_ok_of_spec (set_digest_spec d body)
  obtain ⟨⟨o, e'⟩, hr, hrec, hc', hh'⟩ := exists_ok_of_spec (recognize_spec e sealed)
  refine ⟨tag, d', sealed, hs, ?_, hc⟩
  have hlen : 9 ≤ (nats body.val).length := by simp
  have hround := Tor1.recognize_sealBody (runningOf d.digest) (nats body.val)
    (runningOf_wide _) hlen
  simp only at hseal hrec
  rw [← hseal] at hround
  rw [he, hround] at hrec
  simp only [Prod.mk.injEq] at hrec
  obtain ⟨ho, hrun⟩ := hrec
  obtain ⟨t, rfl, ht⟩ : ∃ t, o = some t ∧ nats t.val = nats tag.val := by
    cases o <;> simp_all
  have htag : t = tag := Std.Array.ext _ _ (nats_inj.mp ht)
  subst htag
  have hdig : e'.digest = d'.digest := by
    apply sha1_ext
    · rw [hh', he, hh]
    · simp only [runningOf, Tor1.Running.mk.injEq] at hrun
      exact nats_inj.mp hrun.2
  rw [hr]
  cases e'
  simp_all

/-- A cipher state as the specification's stream. -/
def streamOf {n : Std.Usize} (c : aes_gcm.ctr.Ctr n) : Tor1.Stream :=
  { key := fun i => (c.keystream i).val, pos := c.used }

/-- One direction of a layer as the specification's hop state. -/
def hopOf (d : crypt.Direction) : Tor1.Hop :=
  { stream := streamOf d.cipher, running := runningOf d.digest }

/-- The hash `sha1::Sha1::new` starts, as the specification's hash function. -/
def sha1Hash (m : List Nat) : List Nat := nats (sha1.digest m).val

/-- The keystream `aes_gcm::ctr::Ctr::new` starts for a key with an all-zero IV, as the
specification's keystream. -/
def ctrKeystream (k : List Nat) (i : Nat) : Nat :=
  (aes_gcm.ctr.keystream k (List.replicate 16 0) i).val

/-- Zeroing a key copy (`<[u8]>::fill`) never fails, so the code after it runs. -/
theorem fill_u8_bind {α : Type} (s : Slice Std.U8) (v : Std.U8) (r : Result α) :
    (do let _ ← core.slice.Slice.fill core.clone.CloneU8 s v; r) = r := by
  have h := core.slice.Slice.fill.spec core.clone.CloneU8 s v (by simp [core.clone.CloneU8])
  revert h
  cases core.slice.Slice.fill core.clone.CloneU8 s v <;>
    simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

/-- `Tor1Layer::new` splits the key material as tor-spec's KDF-RFC5869 does and starts each
direction's running digest from its seed and its stream cipher from its key. -/
theorem tor1_layer_new_spec (material : Std.Array Std.U8 92#usize) :
    crypt.Tor1Layer.new material ⦃ r =>
      ((⟨hopOf r.1.forward, hopOf r.1.backward⟩ : Tor1.Layer), nats r.2.val) =
        Tor1.layerOf sha1Hash ctrKeystream (nats material.val) ⦄ := by
  have hl : material.val.length = 92 := by simp
  unfold crypt.Tor1Layer.new crypt.Direction.new
  simp [lift, Array.to_slice, sha1.DIGEST_LEN, crypt.TOR1_KEY_LEN, core.slice.Slice.split_at,
    core.slice.Slice.copy_from_slice, sha1.Sha1.new, sha1.Sha1.update, aes_gcm.ctr.Ctr11.new,
    Array.to_slice_mut, Array.from_slice, Slice.len, hl, hopOf, streamOf, runningOf, Tor1.layerOf,
    Tor1.sha1Len, Tor1.keyLen, List.replicate_succ, fill_u8_bind, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, List.take_take]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The client's hops: its tor1 and CGO layers, and the virtual hop when it has one. -/
def hopsOf (c : crypt.ClientCrypt) : Nat :=
  c.tor1.val.length + c.cgo.val.length + if c.virtual_hop.isSome then 1 else 0

/-- A client holds at most `HOPS_MAX` (8) hops, and marks CGO hops only among its relay hops. -/
def Wf (c : crypt.ClientCrypt) : Prop :=
  hopsOf c ≤ 8 ∧ c.cgo_hops.val < 2 ^ (c.tor1.val.length + c.cgo.val.length)

/-- A client starts with no layers and no virtual hop. -/
theorem client_new_spec :
    crypt.ClientCrypt.new ⦃ c => c.tor1.val = [] ∧ c.cgo.val = [] ∧ c.cgo_hops.val = 0 ∧
      c.virtual_hop = none ∧ Wf c ⦄ := by
  simp [crypt.ClientCrypt.new, Wf, hopsOf]

/-- `hops` counts the tor1 and CGO layers and the virtual hop. -/
theorem hops_spec (c : crypt.ClientCrypt) (hc : Wf c) :
    crypt.ClientCrypt.hops c ⦃ n => n.val = hopsOf c ⦄ := by
  unfold crypt.ClientCrypt.hops
  obtain ⟨hc, -⟩ := hc
  unfold hopsOf at hc
  have hl : c.tor1.val.length + c.cgo.val.length ≤ 8 := by split at hc <;> omega
  unfold hopsOf
  cases hv : c.virtual_hop <;>
    simp only [hv, core.option.Option.is_some, core.convert.num.FromUsizeBool.from,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] <;>
    step* <;> scalar_tac

/-- `has_virtual` tells whether the client has its virtual hop. -/
theorem has_virtual_spec (c : crypt.ClientCrypt) :
    crypt.ClientCrypt.has_virtual c ⦃ b => b = c.virtual_hop.isSome ⦄ := by
  simp [crypt.ClientCrypt.has_virtual, core.option.Option.is_some]

/-- `next_hop` hands out the next hop's index while the client has room for a relay hop: fewer than
`HOPS_MAX` (8) hops and no virtual hop. -/
theorem next_hop_spec (c : crypt.ClientCrypt) (hc : Wf c) :
    crypt.ClientCrypt.next_hop c ⦃ r =>
      if hopsOf c < 8 then
        if c.virtual_hop.isSome then r = .Err .VirtualHopPresent
        else ∃ n : Usize, r = .Ok n ∧ n.val = hopsOf c
      else r = .Err .TooManyHops ⦄ := by
  unfold crypt.ClientCrypt.next_hop
  apply WP.spec_bind (hops_spec c hc)
  intro n hn
  by_cases h : hopsOf c < 8
  · have hn' : ¬ (n ≥ crypt.HOPS_MAX) := by simp [crypt.HOPS_MAX]; scalar_tac
    simp only [hn', ↓reduceIte, h]
    apply WP.spec_bind (has_virtual_spec c)
    intro b hb
    subst hb
    cases hv : c.virtual_hop <;> simp_all
  · have hn' : n ≥ crypt.HOPS_MAX := by simp [crypt.HOPS_MAX]; scalar_tac
    simp [hn', h]

/-- `push` adds a tor1 layer for the next hop, up to `HOPS_MAX` (8) hops and never once the
virtual hop is set, and leaves the client as it was when it refuses. The CGO marks don't change,
so the new hop is a tor1 hop. -/
theorem push_spec (c : crypt.ClientCrypt) (layer : crypt.Tor1Layer) (hc : Wf c) :
    crypt.ClientCrypt.push c layer ⦃ r =>
      if hopsOf c < 8 then
        if c.virtual_hop.isSome then r = (.Err .VirtualHopPresent, c)
        else r.1 = .Ok () ∧ r.2.tor1.val = c.tor1.val ++ [layer] ∧ r.2.cgo = c.cgo ∧
          r.2.cgo_hops = c.cgo_hops ∧ r.2.cgo_hops.val.testBit (hopsOf c) = false ∧
          r.2.virtual_hop = none ∧ Wf r.2
      else r = (.Err .TooManyHops, c) ⦄ := by
  unfold crypt.ClientCrypt.push
  apply WP.spec_bind (next_hop_spec c hc)
  intro a ha
  obtain ⟨hw, hk⟩ := hc
  by_cases h : hopsOf c < 8
  · simp only [h, ↓reduceIte] at ha ⊢
    cases hv : c.virtual_hop
    · simp only [hv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      obtain ⟨n, rfl, hn⟩ := ha
      have hh : hopsOf c = c.tor1.val.length + c.cgo.val.length := by simp [hopsOf, hv]
      have hlen : c.tor1.val.length + c.cgo.val.length < 8 := hh ▸ h
      have hr : alloc.vec.Vec.reserve_exact alloc.alloc.Global c.tor1 1#usize = ok c.tor1 := by
        simp [alloc.vec.Vec.reserve_exact]; scalar_tac
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hr]
      apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac))
      intro v hv'
      have hb : (c.cgo_hops.val).testBit (hopsOf c) = false := by
        rw [hh]; exact Nat.testBit_lt_two_pow hk
      have hp : c.cgo_hops.val < 2 ^ (c.tor1.val.length + 1 + c.cgo.val.length) :=
        Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega))
      apply (WP.spec_ok _).mpr
      refine ⟨rfl, hv', rfl, rfl, hb, rfl, ?_, ?_⟩
      · simp only [hopsOf, hv', List.length_append, List.length_singleton, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]
        omega
      · simpa only [hv', List.length_append, List.length_singleton] using hp
    · simp_all
  · simp only [h, ↓reduceIte] at ha ⊢
    simp_all

/-- `push_virtual` sets the onion service's virtual hop after the relay layers, refuses a second
one, and otherwise refuses as `push` does. -/
theorem push_virtual_spec (c : crypt.ClientCrypt) (layer : onion.crypt.HsLayer) (hc : Wf c) :
    crypt.ClientCrypt.push_virtual c layer ⦃ r =>
      if c.virtual_hop.isSome then r = (.Err .VirtualHopPresent, c)
      else if hopsOf c < 8 then
        r.1 = .Ok () ∧ r.2.tor1 = c.tor1 ∧ r.2.cgo = c.cgo ∧ r.2.cgo_hops = c.cgo_hops ∧
          r.2.virtual_hop = some layer ∧ Wf r.2
      else r = (.Err .TooManyHops, c) ⦄ := by
  unfold crypt.ClientCrypt.push_virtual
  apply WP.spec_bind (has_virtual_spec c)
  intro b hb
  subst hb
  cases hv : c.virtual_hop
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (hops_spec c hc)
    intro n hn
    by_cases h : hopsOf c < 8
    · have hn' : ¬ (n ≥ crypt.HOPS_MAX) := by simp [crypt.HOPS_MAX]; scalar_tac
      simp only [hn', ↓reduceIte, h]
      simp_all [Wf, hopsOf]
    · have hn' : n ≥ crypt.HOPS_MAX := by simp [crypt.HOPS_MAX]; scalar_tac
      simp [hn', h]
  · simp
