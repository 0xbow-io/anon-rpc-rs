/-
The HS layer's running SHA3-256 and AES-256-CTR (`RunningSha3`, `Aes256Ctr` in
`src/onion/crypt.rs`) against FIPS 202 and SP 800-38A, which instantiate `HsIface`
(`Proofs/HsLayer.lean`):

- `RsAt rs m`: the running digest `rs` is keccak-kmac's byte sponge of rate 136 octets
  (`Keccak.SpongeBytes.absorb`) after the octets `m`; `update`, `skip 4` and `digest` keep it or
  read it, over keccak-kmac's `keccak_f1600_spec` and `xor_byte_spec`. `sha3` is
  `SpongeBytes.hash 136 0x06 _ 32`, FIPS 202's SHA3-256 by `sha3_eq`.
- `CsAt c S`: the cipher is SP 800-38A counter mode under FIPS 197's AES-256 from the all-zero
  counter block, `S.pos` octets in (aes-gcm's `CtrHost.CtrState`).
- `XorInto`: the named premise for `onion::crypt::xor_into`, which Aeneas does not extract:
  it adds the bytes into the state from octet `offset` on, as `xorByte` one at a time. The
  `onion_crypt` fuzz target checks the HS layer, `xor_into` included, against Arti's.
-/
import AnonRpcTor.Proofs.HsLayer
import AnonRpcTor.Proofs.HsLayerSponge
import KeccakKmac.Proofs.Sponge

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.HsSha3

open Keccak.SpongeBytes Keccak.Lanes keccak_kmac.Spec keccak_kmac.Sponge AnonRpcTor.Proofs.HsSponge
open AnonRpcTor.Spec AnonRpcTor.Proofs AnonRpcTor.Proofs.Tor1Stack

/-- Octets as the sponge's bytes. -/
def u8s (m : List Nat) : List UInt8 := m.map Nat.toUInt8

theorem b8_eq (x : Std.U8) : b8 x = Nat.toUInt8 x.val := by
  apply UInt8.toNat_inj.mp
  simp [b8]

theorem u8s_nats (l : List Std.U8) : u8s (nats l) = l.map b8 := by
  simp [u8s, nats, b8_eq, Function.comp_def]

theorem u8s_append (a b : List Nat) : u8s (a ++ b) = u8s a ++ u8s b := by simp [u8s]

/-- FIPS 202's SHA3-256 of octets, as keccak-kmac's byte sponge computes it. -/
def sha3 (m : List Nat) : List Nat := (hash 136 0x06 (u8s m) 32).map UInt8.toNat

theorem squeeze_len (R n : Nat) (st : Lanes × Nat) : (squeeze R n st).length = n := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => obtain ⟨A, p⟩ := st; simp only [squeeze]; split <;> simp [ih]

theorem sha3_length (m : List Nat) : (sha3 m).length = 32 := by
  unfold sha3 Keccak.SpongeBytes.hash
  simp [squeeze_len]

/-- `sha3` is FIPS 202's SHA3-256 (keccak's `Spec.Bytes.sha3_256`). -/
theorem sha3_eq (m : List Nat) :
    sha3 m = (Keccak.Spec.Bytes.sha3_256 ⟨(u8s m).toArray⟩).data.toList.map UInt8.toNat := by
  rw [sha3_256_hash]; rfl

/-- The running digest `rs` has absorbed the octets `m`. -/
def RsAt (rs : onion.crypt.RunningSha3) (m : List Nat) : Prop :=
  (∀ x ∈ m, x < 256) ∧ rs.pos.val < 136 ∧ (toL rs.lanes, rs.pos.val) = absorb 136 (zeroL, 0) (u8s m)

theorem rate_eq : anon_rpc_tor.keccak_kmac.fips202.SHA3_256_RATE = ok 136#usize := by
  unfold anon_rpc_tor.keccak_kmac.fips202.SHA3_256_RATE _root_.keccak_kmac.fips202.SHA3_256_RATE
  rfl

theorem zero_spec : RsAt { lanes := Std.Array.repeat 25#usize 0#u64, pos := 0#usize } [] := by
  refine ⟨by simp, by simp, ?_⟩
  simp [toL_zero, absorb, u8s]

theorem clone_spec (rs : onion.crypt.RunningSha3) :
    onion.crypt.RunningSha3.Insts.CoreCloneClone.clone rs = ok rs := by
  apply eq_ok_of_spec
  unfold onion.crypt.RunningSha3.Insts.CoreCloneClone.clone
  apply WP.spec_bind (core.array.CloneArray.clone_spec _ _ (fun _ _ => rfl))
  rintro _ rfl
  simp [lift, core.clone.impls.CloneUsize.clone, WP.spec_ok]

theorem rsAt_bound {rs : onion.crypt.RunningSha3} {m : List Nat} (h : RsAt rs m) :
    rs.pos.val < 136 := h.2.1

theorem skip4_spec (rs : onion.crypt.RunningSha3) (m : List Nat) (h : RsAt rs m) :
    onion.crypt.RunningSha3.skip rs 4#usize ⦃ rs' => RsAt rs' (m ++ [0, 0, 0, 0]) ⦄ := by
  obtain ⟨hm, hp, hs⟩ := h
  have hz : u8s (m ++ [0, 0, 0, 0]) = u8s m ++ List.replicate 4 0 := by simp [u8s]
  have habs : absorb 136 (zeroL, 0) (u8s (m ++ [0, 0, 0, 0])) =
      if rs.pos.val + 4 < 136 then (toL rs.lanes, rs.pos.val + 4)
      else (keccakPL 24 (toL rs.lanes), rs.pos.val + 4 - 136) := by
    rw [hz, absorb_append, ← hs, absorb_zeros 136 4 _ _ hp (by omega)]
  have hm' : ∀ x ∈ m ++ [0, 0, 0, 0], x < 256 := by
    intro x hx; simp at hx; rcases hx with hx | hx
    · exact hm x hx
    · omega
  obtain ⟨i1, hi1, hv⟩ := exists_ok_of_spec' (Usize.add_spec (x := rs.pos) (y := 4#usize) (by scalar_tac))
  unfold onion.crypt.RunningSha3.skip
  simp only [rate_eq, bind_ok, massert, show (4#usize : Std.Usize) < 136#usize by scalar_tac, ↓reduceIte,
    hi1]
  by_cases hc : i1 ≥ 136#usize
  · have hc' : ¬ rs.pos.val + 4 < 136 := by scalar_tac
    obtain ⟨i2, hi2, hv2⟩ := exists_ok_of_spec' (Usize.sub_spec (x := i1) (y := 136#usize) (by scalar_tac))
    simp only [hc, ↓reduceIte, keccak_f1600_spec, bind_ok, hi2]
    apply (WP.spec_ok _).mpr
    refine ⟨hm', by scalar_tac, ?_⟩
    rw [habs, toL_ofL]
    simp only [hc', ↓reduceIte]
    simp only [Prod.mk.injEq, true_and]
    scalar_tac
  · have hc' : rs.pos.val + 4 < 136 := by scalar_tac
    simp only [hc, ↓reduceIte]
    apply (WP.spec_ok _).mpr
    refine ⟨hm', by scalar_tac, ?_⟩
    rw [habs]
    simp only [hc', ↓reduceIte]
    simp only [Prod.mk.injEq, true_and]
    scalar_tac

theorem lane_len : onion.crypt.LANE_LEN = 8#usize := by unfold onion.crypt.LANE_LEN; rfl

theorem xor_byte_eq (s : Std.Array Std.U64 25#usize) (pos : Std.Usize) (b : Std.U8) (hp : pos.val < 200) :
    onion.crypt.xor_byte s pos b = _root_.keccak_kmac.sponge.xor_byte s pos b := by
  have hm : pos.val % 8 ≤ UScalar.cMax .Usize := by rw [_root_.keccak_kmac.cMax_usize]; omega
  have hd : pos.val / 8 ≤ UScalar.cMax .Usize := by rw [_root_.keccak_kmac.cMax_usize]; omega
  have hm8 : 8 * (pos.val % 8) ≤ UScalar.cMax .Usize := by rw [_root_.keccak_kmac.cMax_usize]; omega
  have hk : (UScalar.ofNat (ty := .Usize) (pos.val / 8) hd).val < (25#usize : Usize).val := by
    rw [_root_.keccak_kmac.usize_val]; show pos.val / 8 < 25; omega
  unfold onion.crypt.xor_byte _root_.keccak_kmac.sponge.xor_byte
  simp only [_root_.keccak_kmac.lift_eq, bind_ok, lane_len, usize_rem pos 8#usize (by decide) hm, _root_.keccak_kmac.usize_val,
    _root_.keccak_kmac.usize_mul 8 (pos.val % 8) hm8,
    shl_ok _ (UScalar.ofNat (ty := .Usize) (8 * (pos.val % 8)) hm8) (by rw [_root_.keccak_kmac.usize_val]; omega),
    usize_div pos 8#usize (by decide) hd, _root_.keccak_kmac.index_ok _ _ hk,
    _root_.keccak_kmac.update_ok _ _ _ hk, Std.Array.to_slice_mut, core.slice.Slice.get_mut]
  have hk' : pos.val / 8 < s.val.length := by simp; omega
  simp [Std.Array.to_slice, List.getElem?_eq_getElem hk', getElem!_pos s.val (pos.val / 8) hk']
  apply Std.Array.ext
  simp [Std.Array.from_slice, Slice.set_opt, Std.Array.set, list_set_opt_some]

theorem digest_len : onion.crypt.DIGEST_LEN = 32#usize := by unfold onion.crypt.DIGEST_LEN; rfl

theorem div_32_8 : (32#usize / 8#usize : Result Std.Usize) = ok 4#usize := by
  apply eq_ok_of_spec
  apply WP.spec_mono (Usize.div_spec 32#usize (y := 8#usize) (by simp))
  intro z h
  exact UScalar.eq_of_val_eq (by simp [h])

theorem digest_loop_unfold (lanes : Std.Array Std.U64 25#usize) (out : Std.Array Std.U8 32#usize)
    (index : Std.Usize) :
    onion.crypt.RunningSha3.digest_loop lanes out index = (do
      let r ← onion.crypt.RunningSha3.digest_loop.body lanes out index
      match r with
      | ControlFlow.cont (o1, i1) => onion.crypt.RunningSha3.digest_loop lanes o1 i1
      | ControlFlow.done y => ok y) := by
  unfold onion.crypt.RunningSha3.digest_loop
  rw [loop]
  simp only []
  congr 1
  funext r
  cases r with
  | cont x => obtain ⟨a, b⟩ := x; rfl
  | done => rfl

theorem digest_body_done (lanes : Std.Array Std.U64 25#usize) (out : Std.Array Std.U8 32#usize)
    (index : Std.Usize) (h : index.val = 4) :
    onion.crypt.RunningSha3.digest_loop.body lanes out index = ok (ControlFlow.done out) := by
  unfold onion.crypt.RunningSha3.digest_loop.body
  have : ¬ index < 4#usize := by scalar_tac
  simp [digest_len, lane_len, div_32_8, h]

theorem digest_body_cont (lanes : Std.Array Std.U64 25#usize) (out : Std.Array Std.U8 32#usize)
    (index : Std.Usize) (h : index.val < 4) :
    ∃ out' i', onion.crypt.RunningSha3.digest_loop.body lanes out index = ok (ControlFlow.cont (out', i')) ∧
      i'.val = index.val + 1 ∧
      out'.val = out.val.setSlice! (8 * index.val) (core.num.U64.to_le_bytes lanes.val[index.val]!).val := by
  unfold onion.crypt.RunningSha3.digest_loop.body
  have hlt : index < 4#usize := by scalar_tac
  obtain ⟨i1, hi1, hv1⟩ := exists_ok_of_spec' (Usize.mul_spec (x := index) (y := 8#usize) (by scalar_tac))
  obtain ⟨i2, hi2, hv2⟩ := exists_ok_of_spec' (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  obtain ⟨i3, hi3, hv3⟩ := exists_ok_of_spec' (Usize.mul_spec (x := i2) (y := 8#usize) (by scalar_tac))
  have hc : i1.val ≤ i3.val ∧ i3.val ≤ 32 := by scalar_tac
  have hk : index.val < lanes.val.length := by simp; omega
  simp [digest_len, lane_len, div_32_8, h, hi1, hi2, hi3, hc, lift, Std.Array.to_slice_mut,
    Std.Array.to_slice, core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
    core.slice.Slice.get, List.getElem?_eq_getElem hk, core.slice.Slice.copy_from_slice]
  have h8 : (core.num.U64.to_le_bytes lanes.val[index.val]).val.length = 8 := by simp
  have hl : (List.slice i1.val i3.val out.val).length = 8 := by
    simp [List.slice]; scalar_tac
  simp only [Slice.len, Slice.from_val, hl, h8, ↓reduceIte, bind_ok,
    show i3.val - i1.val = 8 by scalar_tac]
  refine ⟨_, i2, rfl, by scalar_tac, ?_⟩
  rw [Std.Array.from_slice_val _ _ (by simp [h8])]
  simp [hv1, Nat.mul_comm]

theorem digest_loop_spec (lanes : Std.Array Std.U64 25#usize) (n : Nat) :
    ∀ (out : Std.Array Std.U8 32#usize) (index : Std.Usize), index.val + n = 4 →
      (∀ j < 8 * index.val, out.val[j]! = byteU lanes j) →
      ∃ out', onion.crypt.RunningSha3.digest_loop lanes out index = ok out' ∧
        ∀ j < 32, out'.val[j]! = byteU lanes j := by
  induction n with
  | zero =>
    intro out index hn hj
    refine ⟨out, ?_, fun j h => hj j (by omega)⟩
    rw [digest_loop_unfold, digest_body_done _ _ _ (by omega)]
    simp
  | succ n ih =>
    intro out index hn hj
    obtain ⟨out', i', hb, hi, hv⟩ := digest_body_cont lanes out index (by omega)
    have h8 : (core.num.U64.to_le_bytes lanes.val[index.val]!).val.length = 8 := by simp
    have hl : out.val.length = 32 := by simp
    obtain ⟨o, ho, hos⟩ := ih out' i' (by omega) (by
      intro j hj'
      rw [hv]
      by_cases hc : j < 8 * index.val
      · have e : (out.val.setSlice! (8 * index.val)
            (core.num.U64.to_le_bytes lanes.val[index.val]!).val)[j]! = out.val[j]! := by
          simp_lists
        rw [e]; exact hj j hc
      · have hj8 : j - 8 * index.val < 8 := by omega
        have hj32 : j < 32 := by omega
        have e : (out.val.setSlice! (8 * index.val)
            (core.num.U64.to_le_bytes lanes.val[index.val]!).val)[j]! =
            (core.num.U64.to_le_bytes lanes.val[index.val]!).val[j - 8 * index.val]! := by
          simp_lists
        rw [e]
        have := le_bytes_byteU lanes (8 * index.val) (j - 8 * index.val) (by omega) hj8
        rw [show 8 * index.val / 8 = index.val by omega,
          show 8 * index.val + (j - 8 * index.val) = j by omega] at this
        exact this)
    refine ⟨o, ?_, hos⟩
    rw [digest_loop_unfold, hb]
    simpa using ho

theorem b8_toNat (x : Std.U8) : (b8 x).toNat = x.val := by simp [b8]

theorem sub_136_1 : (136#usize - 1#usize : Result Std.Usize) = ok 135#usize := by
  apply eq_ok_of_spec
  apply WP.spec_mono (Usize.sub_spec (by simp))
  intro z ⟨h, _⟩
  exact UScalar.eq_of_val_eq (by simp [h])

theorem digest_spec (rs : onion.crypt.RunningSha3) (m : List Nat) (h : RsAt rs m) :
    onion.crypt.RunningSha3.digest rs ⦃ d => nats d.val = sha3 m ⦄ := by
  obtain ⟨hm, hp, hs⟩ := h
  have hp' : rs.pos < 136#usize := by scalar_tac
  set L := ofL (keccakPL 24 (xorByte (xorByte (toL rs.lanes) rs.pos.val 0x06) 135 0x80)) with hL
  obtain ⟨o, ho, hos⟩ := digest_loop_spec L 4 (Std.Array.repeat 32#usize 0#u8) 0#usize (by simp)
    (by simp)
  have e : onion.crypt.RunningSha3.digest rs = ok o := by
    unfold onion.crypt.RunningSha3.digest
    simp only [rate_eq, bind_ok, massert, hp', ↓reduceIte, anon_rpc_tor.keccak_kmac.sponge.Domain.SHA3,
      _root_.keccak_kmac.sponge.Domain.byte, xor_byte_eq _ _ _ (show rs.pos.val < 200 by omega),
      xor_byte_spec _ _ _ (show rs.pos.val < 200 by omega), sub_136_1,
      xor_byte_eq _ 135#usize _ (by simp), xor_byte_spec _ 135#usize _ (by simp), toL_ofL,
      keccak_f1600_spec, b8_sha3, b8_0x80]
    rw [← ho]
    rfl
  rw [e]
  apply (WP.spec_ok _).mpr
  have hpad : toL L = pad 136 0x06 (absorb 136 (zeroL, 0) (u8s m)) := by
    rw [hL, toL_ofL, ← hs]; rfl
  unfold sha3 Keccak.SpongeBytes.hash
  rw [show (Vector.replicate 25 0 : Lanes) = zeroL from rfl, ← hpad,
    squeeze_head 136 (toL L) 32 0 (by omega)]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < 32 := by simpa using h2
  simp only [nats, List.getElem_map, List.getElem_range, Nat.zero_add]
  rw [← byteU_spec L j (by omega), b8_toNat, ← hos j hj]
  simp [getElem!_pos o.val j (by simpa using hj)]

/-- The named premise for `onion::crypt::xor_into`: it adds `bytes` into the state from octet
`offset` on, one octet at a time, for a run that ends inside the block. The `onion_crypt` fuzz
target checks it against Arti's.

The pinned Aeneas (charon 0.1.322) cannot extract it, and the Rust is frozen. Charon translates
it, but Aeneas stops with an internal error on the loop at `src/onion/crypt.rs` 111:4-114:5,
`for (lane, word) in lanes.iter_mut().skip(at / LANE_LEN).zip(words)`, raised in
`interp/InterpBorrows.ml` line 2084, from `destructure_abs`. The loop's fixed point holds the
iterator, a `Zip<Skip<IterMut<'_, u64>>, Iter<'_, [u8; 8]>>` with a mutable borrow of `lanes`
inside it, in a loop abstraction that Aeneas cannot destructure. Lean's library also has no
`Iterator::zip` or `skip`. The same error stands with `-loops-to-rec`, `-loops-no-rec` and
`-strict-joins`, with the function alone as the root and with the crate's whole root set. Making
Charon translate the std adapters' bodies (`--include` of `core::iter::adapters::{zip, skip}` and
`core::slice::iter`) is worse: Aeneas rejects their mixed type and function recursion groups
and then cannot translate even `xor_into`'s signature. -/
def XorInto : Prop :=
  ∀ (lanes : Std.Array Std.U64 25#usize) (offset : Std.Usize) (bytes : Slice Std.U8),
    offset.val + bytes.length ≤ 136 →
    onion.crypt.xor_into lanes offset bytes =
      ok (ofL (xorList (toL lanes) offset.val (bytes.val.map b8)))

theorem update_loop_unfold (rs : onion.crypt.RunningSha3) (rest : Slice Std.U8) :
    onion.crypt.RunningSha3.update_loop rs rest = (do
      let r ← onion.crypt.RunningSha3.update_loop.body rs rest
      match r with
      | ControlFlow.cont (r1, l1) => onion.crypt.RunningSha3.update_loop r1 l1
      | ControlFlow.done y => ok y) := by
  unfold onion.crypt.RunningSha3.update_loop
  rw [loop]
  simp only []
  congr 1
  funext r
  cases r with
  | cont x => obtain ⟨a, b⟩ := x; rfl
  | done => rfl

theorem update_body_done (rs : onion.crypt.RunningSha3) (rest : Slice Std.U8) (h : rest.length = 0) :
    onion.crypt.RunningSha3.update_loop.body rs rest = ok (ControlFlow.done rs) := by
  unfold onion.crypt.RunningSha3.update_loop.body
  simp [core.slice.Slice.is_empty, h]

theorem update_body_cont (hx : XorInto) (rs : onion.crypt.RunningSha3) (m : List Nat) (hR : RsAt rs m)
    (rest : Slice Std.U8) (h : 0 < rest.length) :
    ∃ rs' later, onion.crypt.RunningSha3.update_loop.body rs rest = ok (ControlFlow.cont (rs', later)) ∧
      later.length < rest.length ∧ ∃ k, later.val = rest.val.drop k ∧
        RsAt rs' (m ++ nats (rest.val.take k)) := by
  obtain ⟨hm, hp, hs⟩ := hR
  have h136 : (136#usize : Std.Usize).val = 136 := by simp
  have hp' : rs.pos < 136#usize := by scalar_tac
  obtain ⟨i1, hi1, hv1⟩ := exists_ok_of_spec' (Usize.sub_spec (x := 136#usize) (y := rs.pos) (by scalar_tac))
  set k := min i1.val rest.length with hk
  have hkpos : 0 < k := by omega
  have hkle : rs.pos.val + k ≤ 136 := by omega
  unfold onion.crypt.RunningSha3.update_loop.body
  simp only [core.slice.Slice.is_empty, show ¬ (rest.length = 0) by omega, decide_false, bind_ok,
    Bool.false_eq_true, ↓reduceIte, rate_eq, massert, hp', hi1, lift]
  generalize ht : core.cmp.impls.OrdUsize.min i1 rest.len = t
  have htv : t.val = k := by
    rw [← ht, hk]; simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  have hkl : k ≤ rest.length := by omega
  have hsplit : core.slice.Slice.split_at rest t =
      ok (Slice.from (rest.val.take k) (by scalar_tac), Slice.from (rest.val.drop k) (by scalar_tac)) := by
    simp [core.slice.Slice.split_at, htv, hkl]
  have hnow : (Slice.from (rest.val.take k) (by scalar_tac) : Slice Std.U8).length = k := by
    simp only [Slice.length, Slice.from_val, List.length_take]; simp [Slice.length] at hkl; omega
  have hlat : (Slice.from (rest.val.drop k) (by scalar_tac) : Slice Std.U8).length < rest.length := by
    simp only [Slice.length, Slice.from_val, List.length_drop]; simp [Slice.length] at hkl h; omega
  obtain ⟨i3, hi3, hv3⟩ := exists_ok_of_spec' (Usize.add_spec (x := rs.pos) (y := t) (by scalar_tac))
  have hxo := hx rs.lanes rs.pos _ (by rw [hnow]; omega)
  rw [hsplit]
  simp only [bind_ok, hi3]
  have habs : absorb 136 (zeroL, 0) (u8s (m ++ nats (rest.val.take k))) =
      if rs.pos.val + k = 136 then
        (keccakPL 24 (xorList (toL rs.lanes) rs.pos.val ((rest.val.take k).map b8)), 0)
      else (xorList (toL rs.lanes) rs.pos.val ((rest.val.take k).map b8), rs.pos.val + k) := by
    have hlk : ((rest.val.take k).map b8).length = k := by
      simp only [List.length_map, List.length_take]; simp [Slice.length] at hkl; omega
    rw [u8s_append, absorb_append, ← hs, u8s_nats,
      absorb_chunk 136 _ _ _ hp (by rw [hlk]; omega), hlk]
  have hm' : ∀ x ∈ m ++ nats (rest.val.take k), x < 256 := by
    intro x hx'
    simp only [List.mem_append] at hx'
    rcases hx' with hx' | hx'
    · exact hm x hx'
    · simp only [nats, List.mem_map] at hx'
      obtain ⟨y, -, rfl⟩ := hx'
      exact y.hBounds
  by_cases hc : i3 = 136#usize
  · have hc' : rs.pos.val + k = 136 := by scalar_tac
    simp only [hc, ↓reduceIte, keccak_f1600_spec, bind_ok]
    refine ⟨_, _, by simp [hxo]; rfl, hlat, k, Slice.from_val _ _, hm', by simp, ?_⟩
    rw [habs]; simp [hc', toL_ofL]
  · have hi3v : i3.val ≠ 136 := fun e => hc (UScalar.eq_of_val_eq (by simp [e]))
    have hc' : ¬ rs.pos.val + k = 136 := by omega
    simp only [hc, ↓reduceIte]
    refine ⟨{ lanes := _, pos := i3 }, _, by simp [hxo]; rfl, hlat, k, Slice.from_val _ _, hm', show i3.val < 136 by omega, ?_⟩
    rw [habs]; simp only [hc', ↓reduceIte, toL_ofL, List.map_take, Prod.mk.injEq, true_and]; omega

theorem update_loop_spec (hx : XorInto) (n : Nat) :
    ∀ (rs : onion.crypt.RunningSha3) (m : List Nat) (rest : Slice Std.U8), rest.length ≤ n → RsAt rs m →
      onion.crypt.RunningSha3.update_loop rs rest ⦃ rs' => RsAt rs' (m ++ nats rest.val) ⦄ := by
  induction n with
  | zero =>
    intro rs m rest hn hR
    have h0 : rest.length = 0 := by omega
    have hv : rest.val = [] := List.eq_nil_of_length_eq_zero h0
    rw [update_loop_unfold, update_body_done _ _ h0]
    simp only [bind_ok]
    apply (WP.spec_ok _).mpr
    simpa [hv, nats] using hR
  | succ n ih =>
    intro rs m rest hn hR
    by_cases h0 : rest.length = 0
    · have hv : rest.val = [] := List.eq_nil_of_length_eq_zero h0
      rw [update_loop_unfold, update_body_done _ _ h0]
      simp only [bind_ok]
      apply (WP.spec_ok _).mpr
      simpa [hv, nats] using hR
    · obtain ⟨rs', later, hb, hl, k, hk, hR'⟩ := update_body_cont hx rs m hR rest (by omega)
      rw [update_loop_unfold, hb]
      simp only [bind_ok]
      apply WP.spec_mono (ih rs' _ later (by omega) hR')
      intro r hr
      have e : m ++ nats rest.val = m ++ nats (rest.val.take k) ++ nats later.val := by
        rw [hk, List.append_assoc]; simp [nats, ← List.map_append]
      rw [e]; exact hr

theorem update_spec (hx : XorInto) (rs : onion.crypt.RunningSha3) (m : List Nat) (s : Slice Std.U8)
    (h : RsAt rs m) :
    onion.crypt.RunningSha3.update rs s ⦃ rs' => RsAt rs' (m ++ nats s.val) ⦄ :=
  update_loop_spec hx s.length rs m s (le_refl _) h

/-- FIPS 197's AES-256 key from the octets `k`. -/
def keyOf256 (k : List Nat) : Vector UInt8 (4 * Aead.Spec.Aes.aes256.Nk) :=
  Vector.ofFn fun j => (k.getD j 0).toUInt8

open Aead.Spec in
/-- SP 800-38A's counter-mode keystream under FIPS 197's AES-256 with key `k` from the all-zero
counter block, octet by octet. -/
def ctr256Keystream (k : List Nat) (i : Nat) : Nat :=
  (Ctr.keystream (Gcm.aesCiph Aes.aes256 (keyOf256 k)) zeroBlock i).toNat

open Aead.Spec in
/-- `c` is the stream `S`: counter mode under AES-256 with some key from the all-zero counter
block, `S.pos` octets in, and `S.key` is that keystream. -/
def Stream256At (c : aes_gcm.ctr.Ctr 15#usize) (S : Tor1.Stream) : Prop :=
  ∃ K, AesGcm.CtrHost.CtrState c (Gcm.aesCiph Aes.aes256 K) zeroBlock S.pos ∧
    S.key = fun i => (Ctr.keystream (Gcm.aesCiph Aes.aes256 K) zeroBlock i).toNat

theorem stream256_apply_spec (c : aes_gcm.ctr.Ctr 15#usize) (S : Tor1.Stream) (hS : Stream256At c S)
    (s : Slice Std.U8) :
    aes_gcm.ctr.Ctr.apply c s ⦃ r =>
      nats r.2.val = (S.apply (nats s.val)).1 ∧ Stream256At r.1 (S.apply (nats s.val)).2 ⦄ := by
  obtain ⟨K, hc, hk⟩ := hS
  apply WP.spec_mono (AesGcm.CtrHost.apply_spec c _ _ _ hc s)
  rintro ⟨c', out⟩ ⟨hc', hx⟩
  refine ⟨?_, K, ?_, hk⟩
  · rw [xorAt_nats hx, Tor1.Stream.apply, hk]
  · simpa [Tor1.Stream.apply] using hc'

theorem key256_eq (key : Std.Array Std.U8 32#usize) :
    AesGcm.CtrHost.key256 key = keyOf256 (nats key.val) := by
  apply Vector.ext
  intro j hj
  have hl : key.val.length = 32 := by simp
  simp only [AesGcm.CtrHost.key256, keyOf256, Vector.getElem_ofFn]
  have hj' : j < key.val.length := by rw [hl]; simpa [Aead.Spec.Aes.aes256] using hj
  apply UInt8.toNat_inj.mp
  have hb : key.val[j].val < 256 := key.val[j].hBounds
  simp [Vector.getElem_mk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', toU8_toNat,
    Nat.mod_eq_of_lt hb]
  change ((List.map AesGcm.GhashHash.toU8 key.val).toArray[j]'(by simpa using hj')).toNat = _
  simp [toU8_toNat]

theorem iv_blk : AesGcm.GhashHash.blk onion.crypt.IV = zeroBlock := by
  unfold onion.crypt.IV; exact zero_blk

theorem ctr15_new_spec (hcpu : aes_gcm.cpuHasAes = true) (key : Std.Array Std.U8 32#usize) :
    aes_gcm.ctr.Ctr15.new key onion.crypt.IV ⦃ c =>
      Stream256At c { key := ctr256Keystream (nats key.val), pos := 0 } ⦄ := by
  apply WP.spec_mono (AesGcm.CtrHost.new256_spec hcpu key _)
  intro c hc
  rw [iv_blk, key256_eq] at hc
  exact ⟨_, hc, by funext i; simp only [ctr256Keystream]⟩

/-- The onion-service layer's interface, bound to FIPS 202's SHA3-256 and FIPS 197's AES-256 in
counter mode, under the named premise `XorInto`. -/
def hsIface (hx : XorInto) : HsLayer.HsIface where
  sha3 := sha3
  keystream := ctr256Keystream
  Rs := RsAt
  Cs := Stream256At
  sha3_length := sha3_length
  zero := zero_spec
  update := fun rs m s h => update_spec hx rs m s h
  skip4 := skip4_spec
  digest := digest_spec
  clone := clone_spec
  apply := fun c S s h => stream256_apply_spec c S h s
  new := ctr15_new_spec

theorem hsIface_sha3 (hx : XorInto) : (hsIface hx).sha3 = sha3 := rfl

theorem hsIface_keystream (hx : XorInto) : (hsIface hx).keystream = ctr256Keystream := by
  simp only [hsIface]

/-- `HsLayer::new` over SHA3-256 and AES-256-CTR: rend-spec-v3's key expansion
(`Spec.HsLayer.layerOf`).

`hcpu`: the CPU has the AES instructions (aes-gcm's opaque `cpuHasAes`). This build of aes-gcm
(aarch64 with the `aes` target feature) has no portable or bitsliced engine: `Engine::detect`
is the Armv8 engine alone, and its key expansion asserts `aes::armv8::available`. When
`cpuHasAes` is false, nothing runs and `new` panics (`hs_layer_new_no_aes`). The bitsliced `Portable` engine is
only in the build without the target feature, where `detect` asks `aes::Backend::detect`; aes-gcm
proves that build without the premise (`AesGcm.CtrAndroid.new128_spec`, `new256_spec`), but the
crate's extraction does not use it. -/
theorem new_spec (hx : XorInto) (hcpu : aes_gcm.cpuHasAes = true)
    (material : Std.Array Std.U8 148#usize) :
    ∃ l b, onion.crypt.HsLayer.new material = ok (l, b) ∧
      HsLayer.HsR (hsIface hx) l (Spec.HsLayer.layerOf sha3 ctr256Keystream (nats material.val)).1 ∧
      nats b.val = (Spec.HsLayer.layerOf sha3 ctr256Keystream (nats material.val)).2 := by
  have h := HsLayer.new_spec (hsIface hx) hcpu material
  rw [hsIface_sha3, hsIface_keystream] at h
  exact h

/-- `HsLayer::originate` over SHA3-256 and AES-256-CTR: rend-spec-v3's origination at the layer
(`Spec.HsLayer.originate`). -/
theorem originate_spec (hx : XorInto) (l : onion.crypt.HsLayer) (L : Tor1.Layer)
    (hR : HsLayer.HsR (hsIface hx) l L) (body : Std.Array Std.U8 509#usize) :
    ∃ tag l' body', onion.crypt.HsLayer.originate l body = ok (tag, l', body') ∧
      nats tag.val = (Spec.HsLayer.originate L (nats body.val)).1 ∧
      nats body'.val = (Spec.HsLayer.originate L (nats body.val)).2.1 ∧
      HsLayer.HsR (hsIface hx) l' (Spec.HsLayer.originate L (nats body.val)).2.2 :=
  HsLayer.originate_spec (hsIface hx) l L hR body

/-- `HsLayer::decrypt` over SHA3-256 and AES-256-CTR: rend-spec-v3's reception at the layer
(`Spec.HsLayer.decrypt`). -/
theorem decrypt_spec (hx : XorInto) (l : onion.crypt.HsLayer) (L : Tor1.Layer)
    (hR : HsLayer.HsR (hsIface hx) l L) (body : Std.Array Std.U8 509#usize) :
    ∃ o l' body', onion.crypt.HsLayer.decrypt l body = ok (o, l', body') ∧
      o.map (fun t => nats t.val) = (Spec.HsLayer.decrypt L (nats body.val)).1 ∧
      nats body'.val = (Spec.HsLayer.decrypt L (nats body.val)).2.1 ∧
      HsLayer.HsR (hsIface hx) l' (Spec.HsLayer.decrypt L (nats body.val)).2.2 :=
  HsLayer.decrypt_spec (hsIface hx) l L hR body

theorem ctr15_new_no_aes (h : aes_gcm.cpuHasAes = false) (key : Std.Array Std.U8 32#usize)
    (iv : Std.Array Std.U8 16#usize) :
    aes_gcm.ctr.Ctr15.new key iv = fail .assertionFailure := by
  have hq : Slice.len (Std.Array.to_slice key) = 32#usize := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val]; simp
  unfold aes_gcm.ctr.Ctr15.new aes_gcm.ctr.Engine.detect aes_gcm.ctr.Engine.armv8
    aes_gcm.ctr.Engine.key_len_is_valid aes_gcm.aes.armv8.expand aes_gcm.aes.armv8.available
  simp [lift, h, massert, AesGcm.CtrHost.r128, AesGcm.CtrHost.r256, hq]

/-- Without the CPU's AES instructions, `HsLayer::new` panics: no engine runs. This build of
aes-gcm (aarch64 with the `aes` target feature) has only the Armv8 engine, whose key expansion
asserts `aes::armv8::available`, which the model reads as the opaque `cpuHasAes`. -/
theorem hs_layer_new_no_aes (hx : XorInto) (h : aes_gcm.cpuHasAes = false)
    (material : Std.Array Std.U8 148#usize) :
    onion.crypt.HsLayer.new material = fail .assertionFailure := by
  have hl : material.val.length = 148 := by simp
  have hU : ∀ S : Slice Std.U8, ∃ rs, onion.crypt.RunningSha3.update
      { lanes := Std.Array.repeat 25#usize 0#u64, pos := 0#usize } S = ok rs := fun S =>
    let ⟨rs, e, _⟩ := exists_ok_of_spec' (update_spec hx _ [] S zero_spec)
    ⟨rs, e⟩
  let F := fun S => Classical.choose (hU S)
  have hF : ∀ S, onion.crypt.RunningSha3.update
      { lanes := Std.Array.repeat 25#usize 0#u64, pos := 0#usize } S = ok (F S) :=
    fun S => Classical.choose_spec (hU S)
  unfold onion.crypt.HsLayer.new onion.crypt.Direction.new onion.crypt.RunningSha3.new
  simp only [guard_set_bind, bind_ok, lift, Std.Array.to_slice, onion.crypt.DIGEST_LEN,
    onion.crypt.KEY_LEN, core.slice.Slice.split_at, core.slice.Slice.copy_from_slice,
    Std.Array.to_slice_mut, Slice.len, hl, hF, ctr15_new_no_aes h]
  simp

end AnonRpcTor.Proofs.HsSha3
