/-
`HsLayer::{new, originate, decrypt}` (`src/onion/crypt.rs`) against rend-spec-v3's onion-service
layer (`Spec.HsLayer`), for any running SHA3-256 digest and AES-256-CTR cipher that meet
`HsIface`: what `RunningSha3::{update, skip, digest}` and `Ctr::{new, apply}` do.
`Proofs.HsSha3` proves the running digest's fields from keccak-kmac's sponge, with `xor_into`
a named premise.

- `set_digest_spec` and `recognize_spec`: one direction seals and recognizes a cell as
  `Spec.Crypt`'s `sealBody` and `recognize` say, the SENDME tag the first `SENDME_TAG_LEN`
  octets of the digest.
- `originate_spec`, `decrypt_spec`, `new_spec`: the layer.
-/
import AnonRpcTor.Proofs.Crypt
import AnonRpcTor.Proofs.Tor1Loops
import AnonRpcTor.Spec.HsLayer

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.HsLayer

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1 AnonRpcTor.Proofs AnonRpcTor.Proofs.Tor1Stack

/-- What the layer needs of its running digest and its cipher. `Rs rs m` says the running digest
`rs` has absorbed the octets `m`; `Cs c S` says the cipher `c` is at the stream `S`. -/
structure HsIface where
  sha3 : List Nat → List Nat
  keystream : List Nat → Nat → Nat
  Rs : onion.crypt.RunningSha3 → List Nat → Prop
  Cs : aes_gcm.ctr.Ctr 15#usize → Stream → Prop
  sha3_length : ∀ m, (sha3 m).length = 32
  zero : Rs { lanes := Std.Array.repeat 25#usize 0#u64, pos := 0#usize } []
  update : ∀ rs m (s : Slice Std.U8), Rs rs m →
    onion.crypt.RunningSha3.update rs s ⦃ rs' => Rs rs' (m ++ nats s.val) ⦄
  skip4 : ∀ rs m, Rs rs m →
    onion.crypt.RunningSha3.skip rs 4#usize ⦃ rs' => Rs rs' (m ++ [0, 0, 0, 0]) ⦄
  digest : ∀ rs m, Rs rs m →
    onion.crypt.RunningSha3.digest rs ⦃ d => nats d.val = sha3 m ⦄
  clone : ∀ rs, onion.crypt.RunningSha3.Insts.CoreCloneClone.clone rs = ok rs
  apply : ∀ c S (s : Slice Std.U8), Cs c S →
    aes_gcm.ctr.Ctr.apply c s ⦃ r => nats r.2.val = (S.apply (nats s.val)).1 ∧
      Cs r.1 (S.apply (nats s.val)).2 ⦄
  new : aes_gcm.cpuHasAes = true → ∀ (k : Std.Array Std.U8 32#usize),
    aes_gcm.ctr.Ctr15.new k onion.crypt.IV ⦃ c => Cs c { key := keystream (nats k.val), pos := 0 } ⦄

variable (I : HsIface)

/-- The spec's running digest that absorbed `m`. -/
def runningOf (m : List Nat) : Running := { hash := I.sha3, msg := m }

theorem sendme_tag_spec (d : Std.Array Std.U8 32#usize) :
    ∃ t, onion.crypt.sendme_tag d = ok t ∧ nats t.val = (nats d.val).take 20 := by
  have hl := d.property
  unfold onion.crypt.sendme_tag
  simp [lift, Array.to_slice, Array.to_slice_mut, crypt.SENDME_TAG_LEN, sha1.DIGEST_LEN,
    core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.Slice.copy_from_slice, List.slice, Array.from_slice, hl]
  rw [ite_eq_left (UScalar.eq_of_val_eq (by simp [hl]))]
  simp [hl, nats, List.map_take]

/-- `Direction::set_digest` with its running digest's `update` and `digest` left as they come. -/
theorem set_digest_eq (d : onion.crypt.Direction) (body : Std.Array Std.U8 509#usize)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Std.U8) (l : List Std.U8)
    (hb : body.val = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l)
    (rs : onion.crypt.RunningSha3) (dg : Std.Array Std.U8 32#usize) (tag : Std.Array Std.U8 20#usize)
    (hu : ∀ S : Slice Std.U8,
      S.val = x0 :: 0#u8 :: 0#u8 :: x3 :: x4 :: 0#u8 :: 0#u8 :: 0#u8 :: 0#u8 :: l →
      onion.crypt.RunningSha3.update d.digest S = ok rs)
    (hd : onion.crypt.RunningSha3.digest rs = ok dg) (ht : onion.crypt.sendme_tag dg = ok tag) :
    ∃ body', onion.crypt.Direction.set_digest d body = ok (tag, { d with digest := rs }, body') ∧
      body'.val = [x0, 0#u8, 0#u8, x3, x4] ++ dg.val.take 4 ++ l := by
  have hl := body.property
  rw [hb] at hl
  simp at hl
  unfold onion.crypt.Direction.set_digest
  simp only [lift, bind_ok, Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
    onion.crypt.RECOGNIZED_START, onion.crypt.RECOGNIZED_END, onion.crypt.DIGEST_START,
    onion.crypt.DIGEST_END]
  simp [fill_u8_eq, Array.to_slice, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.Slice.copy_from_slice, hb, hl, List.setSlice!, List.slice, sub_9_5,
    Array.from_slice, Slice.len, hu, hd, ht]

/-- `Direction::recognize` with its running digest's operations left as they come. -/
theorem recognize_eq (d : onion.crypt.Direction) (body : Std.Array Std.U8 509#usize)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Std.U8) (l : List Std.U8)
    (hb : body.val = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l)
    (rs1 rs2 rs3 : onion.crypt.RunningSha3) (dg : Std.Array Std.U8 32#usize)
    (tag : Std.Array Std.U8 20#usize)
    (hc : onion.crypt.RunningSha3.Insts.CoreCloneClone.clone d.digest = ok d.digest)
    (hu1 : ∀ S : Slice Std.U8, S.val = [x0, x1, x2, x3, x4] →
      onion.crypt.RunningSha3.update d.digest S = ok rs1)
    (hs : ∀ z : Std.Usize, z.val = 4 → onion.crypt.RunningSha3.skip rs1 z = ok rs2)
    (hu2 : ∀ S : Slice Std.U8, S.val = l → onion.crypt.RunningSha3.update rs2 S = ok rs3)
    (hd : onion.crypt.RunningSha3.digest rs3 = ok dg) (ht : onion.crypt.sendme_tag dg = ok tag) :
    onion.crypt.Direction.recognize d body =
      ok (if x1 = 0#u8 ∧ x2 = 0#u8 then
            (if [x5, x6, x7, x8] = dg.val.take 4 then (some tag, { d with digest := rs3 })
             else (none, d))
          else (none, d)) := by
  have hl := body.property
  rw [hb] at hl
  simp at hl
  unfold onion.crypt.Direction.recognize
  simp [lift, Array.to_slice, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    onion.crypt.RECOGNIZED_START, onion.crypt.RECOGNIZED_END, onion.crypt.DIGEST_START,
    onion.crypt.DIGEST_END, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    Shared0Slice.Insts.CoreCmpPartialEqArray.ne, listEq, hb, hl, List.slice, sub_9_5,
    hc, hu1, core.slice.Slice.split_at, Slice.len]
  rw [hs _ (by simp), bind_ok, hu2 _ (by simp), bind_ok, hd, bind_ok]
  by_cases h1 : x1 = 0#u8 <;> by_cases h2 : x2 = 0#u8 <;> simp [h1, h2]
  by_cases h3 : [x5, x6, x7, x8] = List.take 4 dg.val
  · simp [h3, ht, Slice.eq_iff, Slice.from_val]
  · simp only [Slice.eq_iff, Slice.from_val, h3, ↓reduceIte]

theorem slice_of (l : List Std.U8) (h : l.length ≤ 509) :
    ∃ S : Slice Std.U8, S.val = l ∧ ∀ T : Slice Std.U8, T.val = l → T = S :=
  ⟨Slice.from l (by have : 509 ≤ Usize.max := by scalar_tac
                    omega), by simp, fun T hT => Slice.ext _ _ (by simp [hT])⟩

/-- `Direction::set_digest` seals the cell as `sealBody` says with its running digest, and
returns the first `SENDME_TAG_LEN` octets of the digest. -/
theorem set_digest_spec (d : onion.crypt.Direction) (m : List Nat) (hR : I.Rs d.digest m)
    (body : Std.Array Std.U8 509#usize) :
    ∃ tag d' body', onion.crypt.Direction.set_digest d body = ok (tag, d', body') ∧
      nats tag.val = (sealBody (runningOf I m) (nats body.val)).1.take 20 ∧
      nats body'.val = (sealBody (runningOf I m) (nats body.val)).2.1 ∧
      I.Rs d'.digest (sealBody (runningOf I m) (nats body.val)).2.2.msg ∧ d'.cipher = d.cipher := by
  have hl := body.property
  rcases hb : body.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
    ⟨x7, _ | ⟨x8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hb] at hl
  obtain ⟨S, hS, hSu⟩ := slice_of (x0 :: 0#u8 :: 0#u8 :: x3 :: x4 :: 0#u8 :: 0#u8 :: 0#u8 :: 0#u8 :: l)
    (by simp; omega)
  obtain ⟨rs, hu, hrs⟩ := exists_ok_of_spec' (I.update d.digest m S hR)
  obtain ⟨dg, hd, hdg⟩ := exists_ok_of_spec' (I.digest rs _ hrs)
  obtain ⟨tag, ht, htag⟩ := sendme_tag_spec dg
  obtain ⟨body', hs, hb'⟩ := set_digest_eq d body x0 x1 x2 x3 x4 x5 x6 x7 x8 l hb rs dg tag
    (fun T hT => by rw [hSu T hT]; exact hu) hd ht
  have hz : clearDigest (clearRecognized
      (nats (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l))) = nats S.val := by
    simp [hb, hS, clearDigest, clearRecognized, withDigest, nats]
  refine ⟨tag, _, body', hs, ?_, ?_, ?_, rfl⟩
  · simp only [sealBody, hz, Running.add, Running.digest, runningOf]
    rw [htag, hdg]
  · simp only [sealBody, hz, Running.add, Running.digest, runningOf]
    rw [hb', ← hdg]
    simp [hS, withDigest, nats, List.map_take]
  · simp only [sealBody, hz, Running.add, runningOf]
    exact hrs

/-- `Direction::recognize` checks the cell as `recognize` says with its running digest, keeps
the running digest only for a cell it recognizes, and returns the first `SENDME_TAG_LEN` octets
of the digest. -/
theorem recognize_spec (d : onion.crypt.Direction) (m : List Nat) (hR : I.Rs d.digest m)
    (body : Std.Array Std.U8 509#usize) :
    ∃ o d', onion.crypt.Direction.recognize d body = ok (o, d') ∧
      o.map (fun t => nats t.val) =
        (recognize (runningOf I m) (nats body.val)).1.map (·.take 20) ∧
      I.Rs d'.digest (recognize (runningOf I m) (nats body.val)).2.msg ∧ d'.cipher = d.cipher := by
  have hl := body.property
  rcases hb : body.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
    ⟨x7, _ | ⟨x8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hb] at hl
  obtain ⟨S1, hS1, hS1u⟩ := slice_of [x0, x1, x2, x3, x4] (by simp)
  obtain ⟨S2, hS2, hS2u⟩ := slice_of l (by omega)
  obtain ⟨rs1, hu1, hrs1⟩ := exists_ok_of_spec' (I.update d.digest m S1 hR)
  obtain ⟨rs2, hs, hrs2⟩ := exists_ok_of_spec' (I.skip4 rs1 _ hrs1)
  obtain ⟨rs3, hu2, hrs3⟩ := exists_ok_of_spec' (I.update rs2 _ S2 hrs2)
  obtain ⟨dg, hd, hdg⟩ := exists_ok_of_spec' (I.digest rs3 _ hrs3)
  obtain ⟨tag, ht, htag⟩ := sendme_tag_spec dg
  have hr := recognize_eq d body x0 x1 x2 x3 x4 x5 x6 x7 x8 l hb rs1 rs2 rs3 dg tag (I.clone _)
    (fun T hT => by rw [hS1u T hT]; exact hu1)
    (fun z hz => by rw [show z = 4#usize from UScalar.eq_of_val_eq (by simp [hz])]; exact hs)
    (fun T hT => by rw [hS2u T hT]; exact hu2) hd ht
  rw [hS1, hS2] at hrs3 hdg
  have hcd : clearDigest (nats (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l)) =
      nats [x0, x1, x2, x3, x4] ++ [0, 0, 0, 0] ++ nats l := by
    simp [clearDigest, withDigest, nats]
  have hrf : recognizedField (nats (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l)) = [0, 0] ↔
      x1 = 0#u8 ∧ x2 = 0#u8 := by
    simp [recognizedField, nats, u8_zero_iff]
  have hdf : digestField (nats (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l)) =
      (nats dg.val).take 4 ↔ [x5, x6, x7, x8] = dg.val.take 4 := by
    rw [show digestField (nats (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l)) =
      nats [x5, x6, x7, x8] by simp [digestField, nats], nats, ← List.map_take, ← nats, nats_inj]
  have hdg' : I.sha3 (m ++ clearDigest (nats (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l))) =
      nats dg.val := by
    rw [hcd, hdg]; simp [List.append_assoc]
  have hrs3' : I.Rs rs3 (m ++ clearDigest (nats (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l))) := by
    rw [hcd]; simpa [List.append_assoc] using hrs3
  rw [hr]
  by_cases h12 : x1 = 0#u8 ∧ x2 = 0#u8
  · have hrf' := hrf.mpr h12
    by_cases h3 : [x5, x6, x7, x8] = dg.val.take 4
    · have hdf' := (hdf.mpr h3)
      refine ⟨some tag, { d with digest := rs3 }, by simp [h12, h3], ?_, ?_, rfl⟩
      · simp only [recognize, hrf', ↓reduceIte, Running.add, Running.digest, runningOf, hdg', hdf']
        simp [htag]
      · simp only [recognize, hrf', ↓reduceIte, Running.add, Running.digest, runningOf, hdg', hdf']
        exact hrs3'
    · have hdf' : ¬ digestField (nats (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l)) =
          (nats dg.val).take 4 := fun h => h3 (hdf.mp h)
      refine ⟨none, d, by simp [h12, h3], ?_, ?_, rfl⟩
      · simp only [recognize, hrf', ↓reduceIte, Running.add, Running.digest, runningOf, hdg', hdf']
        rfl
      · simp only [recognize, hrf', ↓reduceIte, Running.add, Running.digest, runningOf, hdg', hdf']
        exact hR
  · have hrf' : ¬ recognizedField (nats (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l)) =
        [0, 0] := fun h => h12 (hrf.mp h)
    refine ⟨none, d, by simp [h12], ?_, ?_, rfl⟩
    · simp only [recognize, hrf', ↓reduceIte]; rfl
    · simp only [recognize, hrf', ↓reduceIte, runningOf]; exact hR

/-- The extracted direction `d` holds the spec's direction `h`. -/
def DirR (d : onion.crypt.Direction) (h : Hop) : Prop :=
  I.Cs d.cipher h.stream ∧ I.Rs d.digest h.running.msg ∧ h.running.hash = I.sha3

/-- The extracted layer `l` holds the spec's layer `L`. -/
def HsR (l : onion.crypt.HsLayer) (L : Layer) : Prop :=
  DirR I l.forward L.forward ∧ DirR I l.backward L.backward

theorem running_eq {h : Hop} (hh : h.running.hash = I.sha3) : h.running = runningOf I h.running.msg := by
  cases h with
  | mk s r => cases r; simp_all [runningOf]

theorem recognize_hash (r : Running) (b : List Nat) : (recognize r b).2.hash = r.hash := by
  unfold recognize
  split
  · simp only []; split <;> rfl
  · rfl

/-- `HsLayer::originate`: rend-spec-v3's origination at the layer (`Spec.HsLayer.originate`). -/
theorem originate_spec (l : onion.crypt.HsLayer) (L : Layer) (hR : HsR I l L)
    (body : Std.Array Std.U8 509#usize) :
    ∃ tag l' body', onion.crypt.HsLayer.originate l body = ok (tag, l', body') ∧
      nats tag.val = (HsLayer.originate L (nats body.val)).1 ∧
      nats body'.val = (HsLayer.originate L (nats body.val)).2.1 ∧
      HsR I l' (HsLayer.originate L (nats body.val)).2.2 := by
  rcases L with ⟨⟨sf, ⟨hashf, mf⟩⟩, bk⟩
  obtain ⟨⟨hc, hrs, hh⟩, hb⟩ := hR
  simp only at hc hrs hh
  subst hh
  obtain ⟨tag, d', b1, hs, htag, hb1, hrs', hc'⟩ := set_digest_spec I l.forward _ hrs body
  simp only [runningOf] at htag hb1 hrs'
  obtain ⟨⟨c, s2⟩, hap, h1, h2⟩ := exists_ok_of_spec'
    (I.apply d'.cipher sf (Array.to_slice b1) (by rw [hc']; exact hc))
  refine ⟨tag, { l with forward := { d' with cipher := c } }, Array.from_slice b1 s2, ?_, ?_, ?_, ?_⟩
  · unfold onion.crypt.HsLayer.originate
    simp [guard_set_bind, hs, lift, Array.to_slice_mut, hap]
  · simp only [HsLayer.originate, htag]; rfl
  · simp only [HsLayer.originate]
    rw [from_slice_nats _ _ (by rw [h1]; simp [Array.to_slice]), h1]
    simp [Array.to_slice, hb1]
  · refine ⟨⟨?_, ?_, ?_⟩, hb⟩
    · simp only [HsLayer.originate]
      have := h2; simp only [Array.to_slice, Slice.from_val] at this; rw [hb1] at this; exact this
    · simp only [HsLayer.originate]; exact hrs'
    · simp only [HsLayer.originate, sealBody, Running.add]

/-- `HsLayer::decrypt`: rend-spec-v3's reception at the layer (`Spec.HsLayer.decrypt`). -/
theorem decrypt_spec (l : onion.crypt.HsLayer) (L : Layer) (hR : HsR I l L)
    (body : Std.Array Std.U8 509#usize) :
    ∃ o l' body', onion.crypt.HsLayer.decrypt l body = ok (o, l', body') ∧
      o.map (fun t => nats t.val) = (HsLayer.decrypt L (nats body.val)).1 ∧
      nats body'.val = (HsLayer.decrypt L (nats body.val)).2.1 ∧
      HsR I l' (HsLayer.decrypt L (nats body.val)).2.2 := by
  rcases L with ⟨fw, ⟨sb, ⟨hashb, mb⟩⟩⟩
  obtain ⟨hf, ⟨hc, hrs, hh⟩⟩ := hR
  simp only at hc hrs hh
  subst hh
  obtain ⟨⟨c, s2⟩, hap, h1, h2⟩ := exists_ok_of_spec'
    (I.apply l.backward.cipher sb (Array.to_slice body) hc)
  have hb1 : nats (Array.from_slice body s2).val = (sb.apply (nats body.val)).1 := by
    rw [from_slice_nats _ _ (by rw [h1]; simp [Array.to_slice]), h1]
    simp [Array.to_slice]
  obtain ⟨o, d', hr, ho, hrs', hc'⟩ := recognize_spec I { l.backward with cipher := c } _ hrs
    (Array.from_slice body s2)
  simp only [runningOf, hb1] at ho hrs'
  refine ⟨o, { l with backward := d' }, Array.from_slice body s2, ?_, ?_, hb1, hf, ?_, ?_, ?_⟩
  · unfold onion.crypt.HsLayer.decrypt
    simp [guard_set_bind, lift, Array.to_slice_mut, hap, hr]
  · simp only [HsLayer.decrypt, ho, HsLayer.tagLen]
  · simp only [HsLayer.decrypt, hc']
    have := h2; simp only [Array.to_slice, Slice.from_val] at this; exact this
  · simp only [HsLayer.decrypt]; exact hrs'
  · simp only [HsLayer.decrypt, recognize_hash]

/-- `HsLayer::set_digest` then `HsLayer::apply_forward`, as `ClientCrypt::encrypt` calls them on
the virtual hop: rend-spec-v3's origination at the layer (`Spec.HsLayer.originate`), in two
steps. -/
theorem set_digest_forward_spec (l : onion.crypt.HsLayer) (L : Layer) (hR : HsR I l L)
    (body : Std.Array Std.U8 509#usize) :
    ∃ tag l1 b1, onion.crypt.HsLayer.set_digest l body = ok (tag, l1, b1) ∧
      ∃ l' body', onion.crypt.HsLayer.apply_forward l1 b1 = ok (l', body') ∧
      nats tag.val = (HsLayer.originate L (nats body.val)).1 ∧
      nats body'.val = (HsLayer.originate L (nats body.val)).2.1 ∧
      HsR I l' (HsLayer.originate L (nats body.val)).2.2 := by
  rcases L with ⟨⟨sf, ⟨hashf, mf⟩⟩, bk⟩
  obtain ⟨⟨hc, hrs, hh⟩, hb⟩ := hR
  simp only at hc hrs hh
  subst hh
  obtain ⟨tag, d', b1, hs, htag, hb1, hrs', hc'⟩ := set_digest_spec I l.forward _ hrs body
  simp only [runningOf] at htag hb1 hrs'
  obtain ⟨⟨c, s2⟩, hap, h1, h2⟩ := exists_ok_of_spec'
    (I.apply d'.cipher sf (Array.to_slice b1) (by rw [hc']; exact hc))
  refine ⟨tag, { l with forward := d' }, b1, ?_, { l with forward := { d' with cipher := c } },
    Array.from_slice b1 s2, ?_, ?_, ?_, ?_⟩
  · unfold onion.crypt.HsLayer.set_digest
    simp [hs]
  · unfold onion.crypt.HsLayer.apply_forward
    simp [lift, Array.to_slice_mut, hap]
  · simp only [HsLayer.originate, htag]; rfl
  · simp only [HsLayer.originate]
    rw [from_slice_nats _ _ (by rw [h1]; simp [Array.to_slice]), h1]
    simp [Array.to_slice, hb1]
  · refine ⟨⟨?_, ?_, ?_⟩, hb⟩
    · simp only [HsLayer.originate]
      have := h2; simp only [Array.to_slice, Slice.from_val] at this; rw [hb1] at this; exact this
    · simp only [HsLayer.originate]; exact hrs'
    · simp only [HsLayer.originate, sealBody, Running.add]

/-- `HsLayer::apply_backward` then `HsLayer::recognize`, as `ClientCrypt::decrypt` calls them on
the virtual hop: rend-spec-v3's reception at the layer (`Spec.HsLayer.decrypt`), in two steps. -/
theorem backward_recognize_spec (l : onion.crypt.HsLayer) (L : Layer) (hR : HsR I l L)
    (body : Std.Array Std.U8 509#usize) :
    ∃ l1 body', onion.crypt.HsLayer.apply_backward l body = ok (l1, body') ∧
      ∃ o l', onion.crypt.HsLayer.recognize l1 body' = ok (o, l') ∧
      o.map (fun t => nats t.val) = (HsLayer.decrypt L (nats body.val)).1 ∧
      nats body'.val = (HsLayer.decrypt L (nats body.val)).2.1 ∧
      HsR I l' (HsLayer.decrypt L (nats body.val)).2.2 := by
  rcases L with ⟨fw, ⟨sb, ⟨hashb, mb⟩⟩⟩
  obtain ⟨hf, ⟨hc, hrs, hh⟩⟩ := hR
  simp only at hc hrs hh
  subst hh
  obtain ⟨⟨c, s2⟩, hap, h1, h2⟩ := exists_ok_of_spec'
    (I.apply l.backward.cipher sb (Array.to_slice body) hc)
  have hb1 : nats (Array.from_slice body s2).val = (sb.apply (nats body.val)).1 := by
    rw [from_slice_nats _ _ (by rw [h1]; simp [Array.to_slice]), h1]
    simp [Array.to_slice]
  obtain ⟨o, d', hr, ho, hrs', hc'⟩ := recognize_spec I { l.backward with cipher := c } _ hrs
    (Array.from_slice body s2)
  simp only [runningOf, hb1] at ho hrs'
  refine ⟨{ l with backward := { l.backward with cipher := c } }, Array.from_slice body s2, ?_,
    o, { l with backward := d' }, ?_, ?_, hb1, hf, ?_, ?_, ?_⟩
  · unfold onion.crypt.HsLayer.apply_backward
    simp [lift, Array.to_slice_mut, hap]
  · unfold onion.crypt.HsLayer.recognize
    simp [hr]
  · simp only [HsLayer.decrypt, ho, HsLayer.tagLen]
  · simp only [HsLayer.decrypt, hc']
    have := h2; simp only [Array.to_slice, Slice.from_val] at this; exact this
  · simp only [HsLayer.decrypt]; exact hrs'
  · simp only [HsLayer.decrypt, recognize_hash]

/-- `HsLayer::new` splits the key material as rend-spec-v3's key expansion says, starts each
direction's running digest from its seed and its cipher from its key, and returns the binding
(`Spec.HsLayer.layerOf`). -/
theorem new_spec (hcpu : aes_gcm.cpuHasAes = true) (material : Std.Array Std.U8 148#usize) :
    ∃ l b, onion.crypt.HsLayer.new material = ok (l, b) ∧
      HsR I l (HsLayer.layerOf I.sha3 I.keystream (nats material.val)).1 ∧
      nats b.val = (HsLayer.layerOf I.sha3 I.keystream (nats material.val)).2 := by
  have hl : material.val.length = 148 := by simp
  have hU : ∀ S : Slice Std.U8, ∃ rs, onion.crypt.RunningSha3.update
      { lanes := Std.Array.repeat 25#usize 0#u64, pos := 0#usize } S = ok rs ∧ I.Rs rs (nats S.val) := by
    intro S
    obtain ⟨rs, h1, h2⟩ := exists_ok_of_spec' (I.update _ [] S I.zero)
    exact ⟨rs, h1, by simpa using h2⟩
  have hC : ∀ k : Std.Array Std.U8 32#usize, ∃ c, aes_gcm.ctr.Ctr15.new k onion.crypt.IV = ok c ∧
      I.Cs c { key := I.keystream (nats k.val), pos := 0 } := fun k => exists_ok_of_spec' (I.new hcpu k)
  let F := fun S => Classical.choose (hU S)
  have hF : ∀ S, onion.crypt.RunningSha3.update
      { lanes := Std.Array.repeat 25#usize 0#u64, pos := 0#usize } S = ok (F S) :=
    fun S => (Classical.choose_spec (hU S)).1
  have hF' : ∀ S, I.Rs (F S) (nats S.val) := fun S => (Classical.choose_spec (hU S)).2
  let G := fun k => Classical.choose (hC k)
  have hG : ∀ k, aes_gcm.ctr.Ctr15.new k onion.crypt.IV = ok (G k) :=
    fun k => (Classical.choose_spec (hC k)).1
  have hG' : ∀ k, I.Cs (G k) { key := I.keystream (nats k.val), pos := 0 } :=
    fun k => (Classical.choose_spec (hC k)).2
  unfold onion.crypt.HsLayer.new onion.crypt.Direction.new onion.crypt.RunningSha3.new
  simp only [guard_set_bind, bind_ok, lift, Array.to_slice, onion.crypt.DIGEST_LEN, onion.crypt.KEY_LEN,
    core.slice.Slice.split_at, core.slice.Slice.copy_from_slice, Array.to_slice_mut,
    Slice.len, hl, fill_u8_bind, hF, hG]
  simp
  have hF2 : ∀ S m, nats S.val = m → I.Rs (F S) m := fun S m h => h ▸ hF' S
  have hG2 : ∀ k kf, nats k.val = kf → I.Cs (G k) { key := I.keystream kf, pos := 0 } :=
    fun k kf h => h ▸ hG' k
  refine ⟨⟨⟨hG2 _ _ ?_, hF2 _ _ ?_, rfl⟩, ⟨hG2 _ _ ?_, hF2 _ _ ?_, rfl⟩⟩, ?_⟩ <;>
    simp [HsLayer.layerOf, HsLayer.sha3Len, HsLayer.sKeyLen, HsLayer.bindingLen, nats,
      Array.from_slice, List.map_take, List.map_drop, hl]

end AnonRpcTor.Proofs.HsLayer
