/-
`crypt::Direction::set_digest`, `Direction::recognize`, `Tor1Layer::new` and `ClientCrypt`'s
`new`, `hops`, `has_virtual`, `next_hop`, `push` and `push_virtual` (`src/crypt.rs`) against tor-spec's tor1
relay cell crypto (`Spec.Crypt`), over the crate's own SHA-1 and AES-128-CTR:

- `DigestAt h R`: the hasher `h` is the running digest `R`. `R` hashes with FIPS 180-4's SHA-1
  (`sha1Hash`, sha1's `SpecBytes.hash`), and `h` has absorbed exactly `R`'s octets (sha1's
  `Absorbed`, which `update_spec` keeps and from which `finalize_spec` gives that SHA-1).
- `StreamAt c S`: the cipher `c` is SP 800-38A counter mode under FIPS 197's AES-128 from the
  all-zero counter block, `S.pos` octets in (aes-gcm's `CtrHost.CtrState`), and `S`'s keystream is
  that mode's. `stream_apply_spec`: `Ctr::apply` is `Tor1.Stream.apply`, from aes-gcm's
  `CtrHost.apply_spec`.
- `set_digest_spec`: `set_digest` is `Tor1.sealBody` on the direction's running digest: it zeroes
  `Recognized`, adds the body with a zero `Digest` field to the running digest and writes the
  digest's first four octets into the field. It never fails and keeps the cipher.
- `recognize_spec`: `recognize` is `Tor1.recognize`: a zero `Recognized` field and a match of
  the four `Digest` octets against the running digest of the body with that field zeroed; only a
  recognized body changes the running digest. It never fails and keeps the cipher.
- `recognize_set_digest`: the receiver of a body `set_digest` sealed, holding the sender's
  running digest, recognizes it with the sender's digest and ends with the sender's running digest.
- `tor1_layer_new_spec`: `Tor1Layer::new` is `Tor1.layerOf`, the KDF-RFC5869 split of the key
  material, under FIPS 180-4's SHA-1 and AES-128-CTR with the forward and backward keys and an
  all-zero IV (tor-spec "Relay cells", "Preliminaries" `#ciphers` and `#hash`). It needs
  `cpuHasAes`, the AES instructions aes-gcm's counter mode proofs cover.
- `client_new_spec`, `hops_spec`, `next_hop_spec`, `push_spec`: a client starts with no hops, counts
  its tor1 and CGO layers and its virtual hop, and takes at most `HOPS_MAX` (8); a tor1 layer
  pushed leaves the CGO marks as they were, so its hop is a tor1 hop; each keeps `Wf`.
- `has_virtual_spec`, `push_virtual_spec`: the client holds an onion service's virtual hop apart
  from its tor1 layers, so the virtual hop is the last by construction: `push` refuses a tor1
  layer once it is set, and `push_virtual` refuses a second.
-/
import AnonRpcTor.Proofs.Octets
import AnonRpcTor.Spec.Crypt
import Ct.Proofs.Collections
import Sha1.Proofs.Hash
import AesGcm.Proofs.CtrHost

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

def sha1Hash (m : List Nat) : List Nat :=
  (Sha1.SpecBytes.digest (Sha1.SpecBytes.hash (m.map Nat.toUInt8))).map UInt8.toNat

theorem w8_eq (x : Std.U8) : Sha1.w8 x = Nat.toUInt8 x.val := by
  apply UInt8.toNat_inj.mp
  simp [Sha1.w8]

theorem w8_toNat (x : Std.U8) : (Sha1.w8 x).toNat = x.val := by
  simp [Sha1.w8]

theorem map_w8 (m : List Std.U8) : m.map Sha1.w8 = (nats m).map Nat.toUInt8 := by
  simp [nats, List.map_map, Function.comp_def, w8_eq]

theorem finalize_nats (m : List Std.U8) (h : sha1.Sha1) (hA : Sha1.Absorbed m h) :
    sha1.Sha1.finalize h ⦃ out => nats out.val = sha1Hash (nats m) ⦄ := by
  apply WP.spec_mono (Sha1.finalize_spec m h hA)
  intro out hout
  have := congrArg (List.map UInt8.toNat) hout
  rw [List.map_map] at this
  simp only [Function.comp_def, w8_toNat] at this
  rw [sha1Hash, ← map_w8]
  exact this

theorem toU8_toNat (x : Std.U8) : (AesGcm.GhashHash.toU8 x).toNat = x.val := by
  simp [AesGcm.GhashHash.toU8]

theorem stream_xorFrom_getElem (key : Nat → Nat) (p : Nat) (b : List Nat) (j : Nat) (h : j < b.length) :
    (Tor1.xorFrom key p b)[j]'(by rw [Tor1.xorFrom_length]; exact h) = b[j] ^^^ key (p + j) := by
  induction b generalizing p j with
  | nil => simp at h
  | cons x l ih =>
    cases j with
    | zero => simp [Tor1.xorFrom]
    | succ j =>
      simp only [Tor1.xorFrom, List.getElem_cons_succ]
      rw [ih (p + 1) j (by simpa using h)]
      congr 2; omega

theorem xorAt_nats {ks : Nat → UInt8} {o : Nat} {d0 d : List Std.U8}
    (h : AesGcm.CtrMode.XorAt ks o d0 d) :
    nats d = Tor1.xorFrom (fun i => (ks i).toNat) o (nats d0) := by
  obtain ⟨hl, hj⟩ := h
  apply List.ext_getElem (by simp [Tor1.xorFrom_length, nats, hl])
  intro j h1 h2
  have hj' := hj j (by simpa [nats] using h1)
  rw [stream_xorFrom_getElem _ _ _ _ (by simpa [Tor1.xorFrom_length] using h2)]
  have := congrArg UInt8.toNat hj'
  simp only [UInt8.toNat_xor, toU8_toNat] at this
  have e1 : (nats d)[j] = d[j]!.val := by
    simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [nats] using h1)]
  have e2 : (nats d0)[j]'(by simpa [Tor1.xorFrom_length] using h2) = d0[j]!.val := by
    have : j < d0.length := by simpa [nats, Tor1.xorFrom_length] using h2
    simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem this]
  rw [e1, e2, this]

theorem exists_ok_of_spec {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ y => P y ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

def DigestAt (h : sha1.Sha1) (R : Tor1.Running) : Prop :=
  R.hash = sha1Hash ∧ ∃ m, Sha1.Absorbed m h ∧ R.msg = nats m

open Classical in
/-- The hasher `update` returns. -/
noncomputable def sha1Upd (h : sha1.Sha1) (data : Slice Std.U8) : sha1.Sha1 :=
  if hx : ∃ v, sha1.Sha1.update h data = ok v then hx.choose else h

open Classical in
/-- The digest `finalize` returns. -/
noncomputable def sha1Fin (h : sha1.Sha1) : Std.Array Std.U8 20#usize :=
  if hx : ∃ v, sha1.Sha1.finalize h = ok v then hx.choose else Std.Array.repeat 20#usize 0#u8

theorem choose_ok {α : Type} {x : Result α} {v : α} (hv : x = ok v) (hx : ∃ v, x = ok v) :
    hx.choose = v := by
  have h3 : ok hx.choose = ok v := hx.choose_spec.symm.trans hv
  simpa using h3

theorem upd_spec {m : List Std.U8} {h : sha1.Sha1} (hA : Sha1.Absorbed m h) (data : Slice Std.U8) :
    sha1.Sha1.update h data = ok (sha1Upd h data) ∧ Sha1.Absorbed (m ++ data.val) (sha1Upd h data) := by
  obtain ⟨v, hv, hP⟩ := exists_ok_of_spec (Sha1.update_spec m h data hA)
  have e : sha1Upd h data = v := by
    unfold sha1Upd; split
    · exact choose_ok hv _
    · rename_i hn; exact absurd ⟨v, hv⟩ hn
  rw [e]; exact ⟨hv, hP⟩

theorem fin_spec {m : List Std.U8} {h : sha1.Sha1} (hA : Sha1.Absorbed m h) :
    sha1.Sha1.finalize h = ok (sha1Fin h) ∧ nats (sha1Fin h).val = sha1Hash (nats m) := by
  obtain ⟨v, hv, hP⟩ := exists_ok_of_spec (finalize_nats m h hA)
  have e : sha1Fin h = v := by
    unfold sha1Fin; split
    · exact choose_ok hv _
    · rename_i hn; exact absurd ⟨v, hv⟩ hn
  rw [e]; exact ⟨hv, hP⟩

theorem clone_eq (h : sha1.Sha1) : sha1.Sha1.Insts.CoreCloneClone.clone h = ok h :=
  eq_ok_of_spec (Sha1.clone_spec h)

theorem fill_u8_eq (s : Slice Std.U8) (v : Std.U8) :
    core.slice.Slice.fill core.clone.CloneU8 s v =
      ok (Slice.from (List.replicate s.length v) (by simp)) := by
  apply eq_ok_of_spec
  have h := core.slice.Slice.fill.spec core.clone.CloneU8 s v (by simp)
  apply WP.spec_mono h
  intro s' ⟨_, h2⟩
  exact Slice.ext _ _ (by simp [h2])

theorem sub_9_5 : (9#usize - 5#usize : Result Std.Usize) = ok 4#usize := by
  apply eq_ok_of_spec
  apply WP.spec_mono (Usize.sub_spec (by simp))
  intro z ⟨h, _⟩
  exact UScalar.eq_of_val_eq (by simp [h])

theorem set_digest_spec (d : crypt.Direction) (R : Tor1.Running) (hR : DigestAt d.digest R)
    (body : Std.Array Std.U8 509#usize) :
    crypt.Direction.set_digest d body ⦃ r =>
      nats r.1.val = (Tor1.sealBody R (nats body.val)).1 ∧
      nats r.2.2.val = (Tor1.sealBody R (nats body.val)).2.1 ∧
      DigestAt r.2.1.digest (Tor1.sealBody R (nats body.val)).2.2 ∧ r.2.1.cipher = d.cipher ⦄ := by
  obtain ⟨hh, m, hA, hm⟩ := hR
  rcases R with ⟨hash, msg⟩
  simp only at hh hm
  subst hh hm
  have hu : ∀ data, sha1.Sha1.update d.digest data = ok (sha1Upd d.digest data) :=
    fun data => (upd_spec hA data).1
  have hf : ∀ data, sha1.Sha1.finalize (sha1Upd d.digest data) = ok (sha1Fin (sha1Upd d.digest data)) :=
    fun data => (fin_spec (upd_spec hA data).2).1
  have hn : ∀ data, nats (sha1Fin (sha1Upd d.digest data)).val = sha1Hash (nats (m ++ data.val)) :=
    fun data => (fin_spec (upd_spec hA data).2).2
  have hl := body.property
  rcases hb : body.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
    ⟨x7, _ | ⟨x8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hb] at hl
  unfold crypt.Direction.set_digest
  simp only [lift, bind_ok, Std.Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
    crypt.RECOGNIZED_START, crypt.RECOGNIZED_END, crypt.DIGEST_START, crypt.DIGEST_END]
  simp [fill_u8_eq, Std.Array.to_slice, hu, clone_eq, hf, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.Slice.copy_from_slice, hb, hl, List.setSlice!, List.slice, sub_9_5,
    Std.Array.from_slice, Tor1.sealBody, Slice.len, Tor1.Running.add, Tor1.Running.digest,
    Tor1.clearDigest, Tor1.clearRecognized, Tor1.withDigest]
  refine ⟨?_, ?_, ⟨rfl, _, (upd_spec hA _).2, by simp⟩⟩
  · simp [hn]
  · simp [hn]

theorem nats_inj {l m : List Std.U8} : nats l = nats m ↔ l = m :=
  (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

theorem u8_zero_iff (x : Std.U8) : x.val = 0 ↔ x = 0#u8 :=
  ⟨fun h => UScalar.eq_of_val_eq (by simp [h]), fun h => by simp [h]⟩

theorem u8_distinguishes : ct_choice.Distinguishes (ctEqOf U8.Insts.Ct_choiceTraitsCtEq) :=
  fun a b => ct_choice.u8_ct_difference_spec a b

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


theorem recognize_spec (d : crypt.Direction) (R : Tor1.Running) (hR : DigestAt d.digest R)
    (body : Std.Array Std.U8 509#usize) :
    crypt.Direction.recognize d body ⦃ r =>
      r.1.map (fun t => nats t.val) = (Tor1.recognize R (nats body.val)).1 ∧
      DigestAt r.2.digest (Tor1.recognize R (nats body.val)).2 ∧ r.2.cipher = d.cipher ⦄ := by
  obtain ⟨hh, m, hA, hm⟩ := hR
  rcases R with ⟨hash, msg⟩
  simp only at hh hm
  subst hh hm
  have hu1 : ∀ a, sha1.Sha1.update d.digest a = ok (sha1Upd d.digest a) :=
    fun a => (upd_spec hA a).1
  have hu2 : ∀ a b, sha1.Sha1.update (sha1Upd d.digest a) b = ok (sha1Upd (sha1Upd d.digest a) b) :=
    fun a b => (upd_spec (upd_spec hA a).2 b).1
  have hu3 : ∀ a b c, sha1.Sha1.update (sha1Upd (sha1Upd d.digest a) b) c =
      ok (sha1Upd (sha1Upd (sha1Upd d.digest a) b) c) :=
    fun a b c => (upd_spec (upd_spec (upd_spec hA a).2 b).2 c).1
  have hA3 : ∀ a b c, Sha1.Absorbed (m ++ a.val ++ b.val ++ c.val) (sha1Upd (sha1Upd (sha1Upd d.digest a) b) c) :=
    fun a b c => (upd_spec (upd_spec (upd_spec hA a).2 b).2 c).2
  have hf : ∀ a b c, sha1.Sha1.finalize (sha1Upd (sha1Upd (sha1Upd d.digest a) b) c) =
      ok (sha1Fin (sha1Upd (sha1Upd (sha1Upd d.digest a) b) c)) := fun a b c => (fin_spec (hA3 a b c)).1
  have hn : ∀ a b c, nats (sha1Fin (sha1Upd (sha1Upd (sha1Upd d.digest a) b) c)).val =
      sha1Hash (nats (m ++ a.val ++ b.val ++ c.val)) := fun a b c => (fin_spec (hA3 a b c)).2
  have hl := body.property
  rcases hb : body.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
    ⟨x7, _ | ⟨x8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hb] at hl
  unfold crypt.Direction.recognize
  simp [lift, Std.Array.to_slice, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    crypt.RECOGNIZED_START, crypt.RECOGNIZED_END, crypt.DIGEST_START, crypt.DIGEST_END,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
    listEq, clone_eq, hu1, hu2, hu3, hf, hb, hl,
    List.slice, sub_9_5, Tor1.recognize, Tor1.Running.add, Tor1.Running.digest,
    Tor1.clearDigest, Tor1.withDigest, Tor1.recognizedField, Tor1.digestField]
  have e3 : ∀ t : List Std.U8, [x5.val, x6.val, x7.val, x8.val] = List.take 4 (nats t) ↔
      [x5, x6, x7, x8] = List.take 4 t := by
    intro t
    rw [nats, ← List.map_take, show [x5.val, x6.val, x7.val, x8.val] = nats [x5, x6, x7, x8] from rfl,
      nats_inj]
  have hd0 : DigestAt d.digest { hash := sha1Hash, msg := nats m } := ⟨rfl, m, hA, rfl⟩
  simp only [u8_zero_iff, Slice.eq_iff, Slice.from_val]
  by_cases h1 : x1 = 0#u8 <;> by_cases h2 : x2 = 0#u8 <;> simp [h1, h2, hd0]
  subst h1 h2
  have hn' : nats (sha1Fin (sha1Upd (sha1Upd (sha1Upd d.digest (Slice.from [x0, 0#u8, 0#u8, x3, x4] (by scalar_tac)))
        (Slice.from [0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)))
        ((Slice.from (x0 :: 0#u8 :: 0#u8 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: l)
          (by simp only [List.length_cons, hl]; scalar_tac)).drop 9#usize))).val =
      sha1Hash (nats m ++ x0.val :: 0 :: 0 :: x3.val :: x4.val :: 0 :: 0 :: 0 :: 0 ::
        List.map (fun x => x.val) l) := by
    rw [hn]; simp
  rw [← hn']
  simp only [e3]
  split_ifs <;> simp [hd0]
  refine ⟨rfl, _, hA3 _ _ _, by simp⟩

open Aead.Spec in
/-- A 16-octet key as FIPS 197 reads it. -/
def keyOf (k : List Nat) : Vector UInt8 (4 * Aes.aes128.Nk) := Vector.ofFn fun j => (k.getD j 0).toUInt8

/-- The all-zero initial counter block. -/
def zeroBlock : Aead.Spec.Gcm.Block := Vector.replicate 16 0

open Aead.Spec in
/-- SP 800-38A's counter-mode keystream under FIPS 197's AES-128 with key `k` from the all-zero
counter block, octet by octet. -/
def ctrKeystream (k : List Nat) (i : Nat) : Nat :=
  (Ctr.keystream (Gcm.aesCiph Aes.aes128 (keyOf k)) zeroBlock i).toNat

open Aead.Spec in
/-- `c` is the stream `S`: counter mode under AES-128 with some key from the all-zero counter
block, `S.pos` octets in, and `S.key` is that keystream. -/
def StreamAt (c : aes_gcm.ctr.Ctr 11#usize) (S : Tor1.Stream) : Prop :=
  ∃ K, AesGcm.CtrHost.CtrState c (Gcm.aesCiph Aes.aes128 K) zeroBlock S.pos ∧
    S.key = fun i => (Ctr.keystream (Gcm.aesCiph Aes.aes128 K) zeroBlock i).toNat

theorem stream_apply_spec (c : aes_gcm.ctr.Ctr 11#usize) (S : Tor1.Stream) (hS : StreamAt c S)
    (s : Slice Std.U8) :
    aes_gcm.ctr.Ctr.apply c s ⦃ r =>
      nats r.2.val = (S.apply (nats s.val)).1 ∧ StreamAt r.1 (S.apply (nats s.val)).2 ⦄ := by
  obtain ⟨K, hc, hk⟩ := hS
  apply WP.spec_mono (AesGcm.CtrHost.apply_spec c _ _ _ hc s)
  rintro ⟨c', out⟩ ⟨hc', hx⟩
  refine ⟨?_, K, ?_, hk⟩
  · rw [xorAt_nats hx, Tor1.Stream.apply, hk]
  · simpa [Tor1.Stream.apply] using hc'

theorem key128_eq (key : Std.Array Std.U8 16#usize) : AesGcm.CtrHost.key128 key = keyOf (nats key.val) := by
  apply Vector.ext
  intro j hj
  have hl : key.val.length = 16 := by simp
  simp only [AesGcm.CtrHost.key128, AesGcm.GhashHash.blk, keyOf, Vector.getElem_ofFn]
  have hj' : j < key.val.length := by rw [hl]; simpa [Aead.Spec.Aes.aes128] using hj
  apply UInt8.toNat_inj.mp
  have hb : key.val[j].val < 256 := key.val[j].hBounds
  simp [Vector.getElem_mk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', toU8_toNat,
    Nat.mod_eq_of_lt hb]
  change ((List.map AesGcm.GhashHash.toU8 key.val).toArray[j]'(by simpa using hj')).toNat = _
  simp [toU8_toNat]

theorem zero_blk : AesGcm.GhashHash.blk (Std.Array.repeat 16#usize 0#u8) = zeroBlock := by
  decide

theorem ctr11_new_spec (hcpu : aes_gcm.cpuHasAes = true) (key : Std.Array Std.U8 16#usize) :
    aes_gcm.ctr.Ctr11.new key (Std.Array.repeat 16#usize 0#u8) ⦃ c =>
      StreamAt c { key := ctrKeystream (nats key.val), pos := 0 } ⦄ := by
  apply WP.spec_mono (AesGcm.CtrHost.new128_spec hcpu key _)
  intro c hc
  rw [zero_blk, key128_eq] at hc
  exact ⟨_, hc, by funext i; simp only [ctrKeystream]⟩

/-- One direction of a layer is the hop state `H`. -/
def DirAt (d : crypt.Direction) (H : Tor1.Hop) : Prop :=
  StreamAt d.cipher H.stream ∧ DigestAt d.digest H.running

/-- A layer is the layer state `L`. -/
def LayerAt (l : crypt.Tor1Layer) (L : Tor1.Layer) : Prop :=
  DirAt l.forward L.forward ∧ DirAt l.backward L.backward

theorem direction_new_spec (hcpu : aes_gcm.cpuHasAes = true) (seed : Slice Std.U8)
    (key : Std.Array Std.U8 16#usize) :
    crypt.Direction.new seed key ⦃ d =>
      DirAt d { stream := { key := ctrKeystream (nats key.val), pos := 0 },
                running := { hash := sha1Hash, msg := nats seed.val } } ⦄ := by
  unfold crypt.Direction.new
  apply WP.spec_bind Sha1.new_spec
  intro h0 hA0
  apply WP.spec_bind (Sha1.update_spec [] h0 seed hA0)
  intro h1 hA1
  apply WP.spec_bind (ctr11_new_spec hcpu key)
  intro c hc
  simp only [WP.spec_ok]
  exact ⟨hc, rfl, _, hA1, by simp⟩

theorem fill_u8_bind {α : Type} (s : Slice Std.U8) (v : Std.U8) (r : Result α) :
    (do let _ ← core.slice.Slice.fill core.clone.CloneU8 s v; r) = r := by
  simp [fill_u8_eq]

/-- `Tor1Layer::new` splits the key material as tor-spec's key derivation says and starts each
direction's running SHA-1 from its seed and its AES-128-CTR from its key (`Tor1.layerOf`).

`hcpu`: the CPU has the AES instructions (aes-gcm's opaque `cpuHasAes`). This build of aes-gcm
(aarch64 with the `aes` target feature) has no portable or bitsliced engine: `Engine::detect`
is the Armv8 engine alone, and its key expansion asserts `aes::armv8::available`. When
`cpuHasAes` is false, nothing runs and `new` panics (`tor1_layer_new_no_aes`). The bitsliced `Portable` engine is
only in the build without the target feature, where `detect` asks `aes::Backend::detect`; aes-gcm
proves that build without the premise (`AesGcm.CtrAndroid.new128_spec`, `new256_spec`), but the
crate's extraction does not use it. -/
theorem tor1_layer_new_spec (hcpu : aes_gcm.cpuHasAes = true) (material : Std.Array Std.U8 92#usize) :
    crypt.Tor1Layer.new material ⦃ r =>
      LayerAt r.1 (Tor1.layerOf sha1Hash ctrKeystream (nats material.val)).1 ∧
      nats r.2.val = (Tor1.layerOf sha1Hash ctrKeystream (nats material.val)).2 ⦄ := by
  have hl : material.val.length = 92 := by simp
  unfold crypt.Tor1Layer.new
  simp [lift, Std.Array.to_slice, sha1.DIGEST_LEN, crypt.TOR1_KEY_LEN, core.slice.Slice.split_at,
    core.slice.Slice.copy_from_slice, Std.Array.to_slice_mut, Std.Array.from_slice, Slice.len, hl,
    fill_u8_bind, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, List.take_take]
  apply WP.spec_bind (direction_new_spec hcpu _ _)
  intro d hd
  apply WP.spec_bind (direction_new_spec hcpu _ _)
  intro d1 hd1
  simp only [WP.spec_ok]
  simp [LayerAt, Tor1.layerOf, Tor1.sha1Len, Tor1.keyLen, List.map_take, List.map_drop] at hd hd1 ⊢
  exact ⟨hd, hd1⟩

theorem ctr11_new_no_aes (h : aes_gcm.cpuHasAes = false) (key iv : Std.Array Std.U8 16#usize) :
    aes_gcm.ctr.Ctr11.new key iv = fail .assertionFailure := by
  have hq : Slice.len (Std.Array.to_slice key) = 16#usize := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val]; simp
  unfold aes_gcm.ctr.Ctr11.new aes_gcm.ctr.Engine.detect aes_gcm.ctr.Engine.armv8
    aes_gcm.ctr.Engine.key_len_is_valid aes_gcm.aes.armv8.expand aes_gcm.aes.armv8.available
  simp [lift, h, massert, AesGcm.CtrHost.r128, AesGcm.CtrHost.r256, hq]

theorem direction_new_no_aes (h : aes_gcm.cpuHasAes = false) (seed : Slice Std.U8)
    (key : Std.Array Std.U8 16#usize) :
    crypt.Direction.new seed key = fail .assertionFailure := by
  obtain ⟨h0, e0, hA0⟩ := exists_ok_of_spec Sha1.new_spec
  obtain ⟨h1, e1, -⟩ := exists_ok_of_spec (Sha1.update_spec [] h0 seed hA0)
  unfold crypt.Direction.new
  simp [e0, e1, ctr11_new_no_aes h]

/-- Without the CPU's AES instructions, `Tor1Layer::new` panics: no engine runs. This build of
aes-gcm (aarch64 with the `aes` target feature) has only the Armv8 engine, whose key expansion
asserts `aes::armv8::available`, which the model reads as the opaque `cpuHasAes`. -/
theorem tor1_layer_new_no_aes (h : aes_gcm.cpuHasAes = false) (material : Std.Array Std.U8 92#usize) :
    crypt.Tor1Layer.new material = fail .assertionFailure := by
  have hl : material.val.length = 92 := by simp
  unfold crypt.Tor1Layer.new
  simp [lift, Std.Array.to_slice, sha1.DIGEST_LEN, crypt.TOR1_KEY_LEN, core.slice.Slice.split_at,
    core.slice.Slice.copy_from_slice, Std.Array.to_slice_mut, Std.Array.from_slice, Slice.len, hl,
    fill_u8_bind, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, List.take_take,
    direction_new_no_aes h]

theorem sha1Hash_length (m : List Nat) : (sha1Hash m).length = 20 := by
  simp [sha1Hash, Sha1.SpecBytes.digest, List.length_flatMap, Sha1.beBytes_len]

theorem digestAt_wide {h : sha1.Sha1} {R : Tor1.Running} (hR : DigestAt h R) : R.Wide := by
  intro m
  rw [hR.1, sha1Hash_length]
  omega

/-- The round trip on the extracted code: the receiver of a body `set_digest` sealed, holding the
sender's running digest, recognizes it with the sender's digest, and both end at the sender's
running digest after the body. -/
theorem recognize_set_digest (d e : crypt.Direction) (R : Tor1.Running) (hd : DigestAt d.digest R)
    (he : DigestAt e.digest R) (body : Std.Array Std.U8 509#usize) :
    ∃ tag d' sealed, crypt.Direction.set_digest d body = ok (tag, d', sealed) ∧
      ∃ e', crypt.Direction.recognize e sealed = ok (some tag, e') ∧
        d'.cipher = d.cipher ∧ e'.cipher = e.cipher ∧
        DigestAt d'.digest (Tor1.sealBody R (nats body.val)).2.2 ∧
        DigestAt e'.digest (Tor1.sealBody R (nats body.val)).2.2 := by
  obtain ⟨⟨tag, d', sealed⟩, hs, htag, hseal, hdd, hc⟩ := exists_ok_of_spec (set_digest_spec d R hd body)
  obtain ⟨⟨o, e'⟩, hr, hrec, hee, hc'⟩ := exists_ok_of_spec (recognize_spec e R he sealed)
  refine ⟨tag, d', sealed, hs, e', ?_⟩
  have hlen : 9 ≤ (nats body.val).length := by simp
  have hround := Tor1.recognize_sealBody R (nats body.val) (digestAt_wide hd) hlen
  simp only at hseal hrec hee htag hdd hc hc'
  rw [hseal, hround] at hrec
  rw [hseal, hround] at hee
  obtain ⟨t, rfl, ht⟩ : ∃ t, o = some t ∧ nats t.val = nats tag.val := by
    cases o <;> simp_all
  have htag' : t = tag := Std.Array.ext _ _ (nats_inj.mp ht)
  subst htag'
  exact ⟨hr, hc, hc', hdd, hee⟩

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
