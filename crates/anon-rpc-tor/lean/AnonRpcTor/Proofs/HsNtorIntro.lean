/-
`HsNtorClient::{start, intro_keys, encrypt}` and `padded_len` (`src/onion/ntor.rs`) against
rend-spec-v3's client side of the introduction (`Spec.HsNtor`): `start` keeps the service's keys
and the secret `x` and makes `X = EXP(9, x)`; `intro_keys` is `introKeys`, the first 64 octets of
the SHAKE256 stream; `encrypt` appends the INTRODUCE1 encrypted section `X | ENCRYPTED_DATA | MAC`
to what was in `out`, with AES-256-CTR from FIPS 197 and SP 800-38A as the stream cipher
(`HsSha3.ctr256Keystream`, the onion-service layer's binding); `padded_len` is the plaintext
length that brings the body to 490 octets.

`encrypt` takes `hcpu`: the CPU has the AES instructions (aes-gcm's opaque `cpuHasAes`), as the
onion-service layer's `new_spec` does; the Android carry needs nothing of the CPU.
-/
import AnonRpcTor.Proofs.HsNtorFinish
import AnonRpcTor.Proofs.Ntor3Finish
import AnonRpcTor.Proofs.HsLayerSha3

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.HsNtorIntro

open keccak_kmac.Sponge (b8)
open AnonRpcTor.Spec AnonRpcTor.Proofs
open AnonRpcTor.Proofs.HsNtor (oct t_hsenc_eq m_hsexpand_eq protoid_eq oct_nats)
open AnonRpcTor.Proofs.HsNtorFinish (ShakeHas ShakeOut shake_new_spec shake_update_spec
  shake_finalize_spec fill_ok)

/-- `start` keeps the service's keys and the secret, and makes `X = EXP(9, x)`. -/
theorem start_spec (service : onion.ntor.ServiceKeys) (entropy : Array Std.U8 32#usize) :
    onion.ntor.HsNtorClient.start service entropy ⦃ c =>
      c.service = service ∧ c.secret = entropy ∧
        oct c.public.val = Spec.HsNtor.keygen (oct entropy.val) ⦄ := by
  obtain ⟨g, hg⟩ := Ntor.prims.guard
  unfold onion.ntor.HsNtorClient.start
  simp only [hg, bind_ok]
  step with x25519_base_spec entropy as ⟨pub, hpub⟩
  exact hpub

/-- `public_key` is `X`. -/
theorem public_key_spec (c : onion.ntor.HsNtorClient) :
    onion.ntor.HsNtorClient.public_key c = ok c.public := rfl

/-- The specification's keys of a client. -/
def keysOf (c : onion.ntor.HsNtorClient) : List UInt8 × List UInt8 :=
  Spec.HsNtor.introKeys (oct c.secret.val) (oct c.public.val) (oct c.service.auth_key.val)
    (oct c.service.enc_key.val) (oct c.service.subcredential.val)

theorem from_slice_val32 (a : Array Std.U8 32#usize) (s : Slice Std.U8) (h : s.length = 32) :
    (Array.from_slice a s).val = s.val :=
  Array.from_slice_val _ _ (by simpa [Slice.length] using h)

/-- `intro_keys` is rend-spec-v3's `(ENC_KEY, MAC_KEY)`: the first 32 and the next 32 octets of
`SHAKE256(intro_secret_hs_input | t_hsenc | info)`. -/
theorem intro_keys_spec (c : onion.ntor.HsNtorClient) :
    onion.ntor.HsNtorClient.intro_keys c ⦃ e m =>
      oct e.val = (keysOf c).1 ∧ oct m.val = (keysOf c).2 ⦄ := by
  unfold onion.ntor.HsNtorClient.intro_keys
  step with x25519_spec c.secret c.service.enc_key as ⟨sb, hsb⟩
  step with shake_new_spec as ⟨k0, h0⟩
  simp only [lift, bind_ok]
  step with shake_update_spec _ _ _ h0 as ⟨k1, h1⟩
  step with shake_update_spec _ _ _ h1 as ⟨k2, h2⟩
  step with shake_update_spec _ _ _ h2 as ⟨k3, h3⟩
  step with shake_update_spec _ _ _ h3 as ⟨k4, h4⟩
  step with shake_update_spec _ _ _ h4 as ⟨k5, h5⟩
  step with shake_update_spec _ _ _ h5 as ⟨k6, h6⟩
  step with shake_update_spec _ _ _ h6 as ⟨k7, h7⟩
  step with shake_update_spec _ _ _ h7 as ⟨k8, h8⟩
  simp only [Array.to_slice_mut]
  step with fill_ok
  step with shake_finalize_spec _ _ h8 as ⟨q, hq⟩
  step with Ntor3.squeeze_spec _ _ _ _ hq as ⟨q1, e1, hq1, he1, hoe1⟩
  step with Ntor3.squeeze_spec _ _ _ _ hq1 as ⟨q2, e2, hq2, he2, hoe2⟩
  set M := [] ++ (Array.to_slice sb).val.map b8 ++ (Array.to_slice c.service.auth_key).val.map b8 ++
    (Array.to_slice c.public).val.map b8 ++ (Array.to_slice c.service.enc_key).val.map b8 ++
    onion.ntor.PROTOID.val.map b8 ++ onion.ntor.T_HSENC.val.map b8 ++
    onion.ntor.M_HSEXPAND.val.map b8 ++ (Array.to_slice c.service.subcredential).val.map b8 with hM
  have hMs : M = Spec.HsNtor.EXP (oct c.service.enc_key.val) (oct c.secret.val) ++
      oct c.service.auth_key.val ++ oct c.public.val ++ oct c.service.enc_key.val ++
      Spec.HsNtor.PROTOID ++ Spec.HsNtor.t_hsenc ++ Spec.HsNtor.m_hsexpand ++
      oct c.service.subcredential.val := by
    have hsb' : oct sb.val = Spec.HsNtor.EXP (oct c.service.enc_key.val) (oct c.secret.val) := hsb
    rw [hM, ← protoid_eq, ← t_hsenc_eq, ← m_hsexpand_eq, ← hsb']
    simp [Array.to_slice, oct]
  have l32 : (Array.to_slice (Array.repeat 32#usize 0#u8)).length = 32 := by
    simp [Array.to_slice, Slice.length]
  rw [l32] at hoe1 he1 hoe2 he2
  refine ⟨?_, ?_⟩
  · rw [from_slice_val32 _ _ he1]
    rw [hoe1, List.drop_zero, keysOf, Spec.HsNtor.introKeys, ← hMs, Ntor3.shake_eq,
      Ntor3.shakeH_take _ _ _ (by omega)]
  · rw [from_slice_val32 _ _ he2]
    rw [hoe2, keysOf, Spec.HsNtor.introKeys, ← hMs, Ntor3.shake_eq]

theorem nats_oct (l : List Std.U8) : (oct l).map UInt8.toNat = nats l := by
  simp [oct, nats, b8, List.map_map, Function.comp_def]

theorem xorFrom_length (f : Nat → Nat) (p : Nat) (l : List Nat) :
    (Tor1.xorFrom f p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => simp [Tor1.xorFrom, ih]

theorem zero_iv_blk : AesGcm.GhashHash.blk onion.ntor.ZERO_IV = zeroBlock := by
  unfold onion.ntor.ZERO_IV; exact zero_blk

/-- The INTRODUCE1 encrypted section the specification gives for a client, a header and a
plaintext, under AES-256-CTR. -/
def sectionOf (c : onion.ntor.HsNtorClient) (header plaintext : Slice Std.U8) : List UInt8 :=
  Spec.HsNtor.encryptedSection HsSha3.ctr256Keystream (oct c.secret.val) (oct c.public.val)
    (oct c.service.auth_key.val) (oct c.service.enc_key.val) (oct c.service.subcredential.val)
    (oct header.val) (oct plaintext.val)

/-- `encrypt` appends rend-spec-v3's INTRODUCE1 encrypted section `X | ENCRYPTED_DATA | MAC` to
`out`, keeping what was there, with `ENCRYPTED_DATA` the plaintext under AES-256-CTR from an
all-zero IV with `ENC_KEY` and `MAC = MAC(MAC_KEY, header | X | ENCRYPTED_DATA)`, and hands on the
same client. `hcpu`: the CPU has the AES instructions, as for the onion-service layer. `h`: the
vector's length stays within `usize`. -/
theorem encrypt_spec (hcpu : aes_gcm.cpuHasAes = true) (c : onion.ntor.HsNtorClient)
    (header plaintext : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + plaintext.val.length + 64 ≤ Usize.max) :
    onion.ntor.HsNtorClient.encrypt c header plaintext out ⦃ r =>
      r.1.client = c ∧ ∃ sec, r.2.val = out.val ++ sec ∧ oct sec = sectionOf c header plaintext ⦄ := by
  obtain ⟨g, hg⟩ := Ntor.prims.guard
  unfold onion.ntor.HsNtorClient.encrypt
  simp only [hg, bind_ok]
  step with intro_keys_spec c as ⟨ek, mk, hek, hmk⟩
  simp only [lift, bind_ok]
  step with Ntor3.extend_spec out c.public.to_slice (by simp [Array.to_slice]; omega) as ⟨o1, ho1⟩
  step with Ntor3.extend_spec o1 plaintext (by simp [ho1, Array.to_slice]; omega) as ⟨o2, ho2⟩
  simp only [alloc.vec.Vec.deref_mut, Array.to_slice_mut, onion.keys.KEY_LEN]
  have hol : out.len.val = out.val.length := by simp [alloc.vec.Vec.len]
  step as ⟨i, hi⟩
  have hs1v : o2.slice.val = out.val ++ c.public.val ++ plaintext.val := by
    rw [show o2.slice.val = o2.val from rfl, ho2, ho1]; simp [Array.to_slice]
  have hs1 : o2.slice.length = out.val.length + 32 + plaintext.val.length := by
    simp [Slice.length, hs1v]; omega
  step with NtorKdf.tail_mut_spec _ i (by rw [hs1, hi, hol]; omega) as ⟨o, tback, ho, _htb0, htb⟩
  subst ho
  simp only
  step with AesGcm.CtrHost.new256_spec hcpu ek onion.ntor.ZERO_IV as ⟨cc, hcc⟩
  have hst : HsSha3.Stream256At cc { key := HsSha3.ctr256Keystream (nats ek.val), pos := 0 } := by
    rw [zero_iv_blk, HsSha3.key256_eq] at hcc
    exact ⟨_, hcc, by funext j; simp only [HsSha3.ctr256Keystream]⟩
  have hbody : (o2.slice.drop i).val = plaintext.val := by
    simp [Slice.drop, hs1v, hi, hol]
  step with HsSha3.stream256_apply_spec cc _ hst (o2.slice.drop i) as ⟨cc1, hb1, _hcc1⟩
  obtain ⟨cc2, body1⟩ := cc1
  rw [hbody] at hb1
  have hbl : body1.val.length = plaintext.val.length := by
    have := congrArg List.length hb1
    simp only [nats, List.length_map] at this
    rw [this, Tor1.Stream.apply, xorFrom_length]
    simp [nats]
  have ho3 : (tback (some body1)).val = out.val ++ c.public.val ++ body1.val := by
    rw [htb, hs1v, hi, hol, List.append_assoc out.val, ← List.append_assoc]
    have := Ntor3.setSlice_append (out.val ++ c.public.val) plaintext.val body1.val hbl
    simpa using this
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      ({ slice := tback (some body1) } : alloc.vec.Vec Std.U8).deref { start := out.len } =
      ok (some ((({ slice := tback (some body1) } : alloc.vec.Vec Std.U8).deref).drop out.len)) := by
    unfold core.slice.Slice.get
    show (if _ then _ else _) = _
    rw [if_pos]
    simp [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.val, ho3]
  have hdrop : ((({ slice := tback (some body1) } : alloc.vec.Vec Std.U8).deref).drop out.len).val =
      c.public.val ++ body1.val := by
    simp [alloc.vec.Vec.deref, Slice.drop, alloc.vec.Vec.val, ho3]
  apply WP.spec_bind (Pₘ := fun v => v = ({ slice := tback (some body1) } : alloc.vec.Vec Std.U8))
  · exact (WP.spec_ok _).mpr rfl
  intro out3 hout3
  subst hout3
  rw [hget, bind_ok, core.option.Option.unwrap_or_default, bind_ok]
  step with HsNtor.keyed_spec mk.to_slice as ⟨hs0, hh0⟩
  step with sha3_update_spec _ _ header hh0 as ⟨hs1, hh1⟩
  step with sha3_update_spec _ _ _ hh1 as ⟨hs2, hh2⟩
  step with sha3_finalize_spec _ _ hh2 as ⟨mac, hmac⟩
  step with Ntor3.extend_spec _ mac.to_slice (by
    show (tback (some body1)).val.length + _ ≤ _
    simp [ho3, hbl, Array.to_slice]; omega) as ⟨o4, ho4⟩
  step with fill_ok
  step with fill_ok
  refine ⟨c.public.val ++ body1.val ++ mac.val, ?_, ?_⟩
  · rw [ho4]
    show (tback (some body1)).val ++ _ = _
    simp [ho3, Array.to_slice]
  · have hC : oct body1.val = Spec.HsNtor.streamXor HsSha3.ctr256Keystream (keysOf c).1
        (oct plaintext.val) := by
      rw [oct_nats, hb1, Spec.HsNtor.streamXor, ← hek, nats_oct, nats_oct]
      rfl
    have hM : oct mac.val = Spec.HsNtor.MAC (keysOf c).2
        (oct header.val ++ (oct c.public.val ++ oct body1.val)) := by
      show List.map b8 mac.val = _
      rw [hmac, Spec.HsNtor.MAC, Spec.HsNtor.sha3, Spec.HsNtor.ba, ← hmk, hdrop]
      have hl : (Array.to_slice mk).val.length = (oct mk.val).length := by simp [Array.to_slice, oct]
      rw [hl]
      simp only [oct, Array.to_slice, Slice.from_val, List.map_append, List.append_assoc]
    rw [sectionOf, Spec.HsNtor.encryptedSection]
    show oct (c.public.val ++ body1.val ++ mac.val) = _
    simp only [oct, List.map_append] at hC hM ⊢
    rw [hM, hC]
    simp only [keysOf, List.append_assoc]

/-- `encrypt_spec`'s length premise holds of an empty vector and an empty plaintext. -/
example : ([] : List Std.U8).length + ([] : List Std.U8).length + 64 ≤ Usize.max := by
  simp only [List.length_nil]; scalar_tac

/-- `padded_len` is the specification's padded plaintext length: what brings the INTRODUCE1 body
to 490 octets past the header, `X` and `MAC`, and 0 when the header leaves no room. -/
theorem padded_len_spec (n : Std.Usize) :
    onion.ntor.padded_len n ⦃ r => r.val = Spec.HsNtor.paddedLen n.val ⦄ := by
  unfold onion.ntor.padded_len onion.ntor.ENCRYPTION_OVERHEAD onion.keys.KEY_LEN onion.ntor.MAC_LEN
    onion.ntor.INTRODUCE1_TARGET_LEN
  step*
  simp only [lift, bind_ok, WP.spec_ok, core.num.Usize.saturating_add, core.num.Usize.saturating_sub,
    UScalar.saturating_add, UScalar.saturating_sub]
  have hp : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    rw [this]
    rcases System.Platform.numBits_eq with h | h
    · rw [h]
    · rw [h]; decide
  have hmax : UScalar.max UScalarTy.Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by rw [UScalar.max]
  have mk_val : ∀ x : Nat, ((⟨BitVec.ofNat UScalarTy.Usize.numBits x⟩ : Std.Usize)).val =
      x % 2 ^ UScalarTy.Usize.numBits := fun x => by
    show (BitVec.ofNat _ x).toNat = _
    exact BitVec.toNat_ofNat _ _
  have h490 : (490#usize : Std.Usize).val = 490 := by simp
  rw [mk_val, mk_val, h490, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Spec.HsNtor.paddedLen, Spec.HsNtor.introduce1Max]
  omega

/-- A 100-octet header leaves 326 octets for the padded plaintext. -/
example : onion.ntor.padded_len 100#usize ⦃ r => r.val = 326 ⦄ := padded_len_spec _

end AnonRpcTor.Proofs.HsNtorIntro
