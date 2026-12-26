/-
`handshake.rs`'s ntor v3 key derivation against tor-spec section 5.1.4.3 (`Spec.Ntor3`):
`message_kdf` is the phase-one `KDF` and the `MAC` prefix, `final_keys` reads `ENC_K2` from
`KDF(NTOR_KEY_SEED, t_final)` and decrypts the relay's message with AES-256 in counter mode
(SP 800-38A, aes-gcm's `CtrHost` theorems), and `Ntor3Client::finish` runs `final_keys` exactly
when `AUTH` checks. SHAKE256 comes from keccak-kmac's theorems (`Sp800185.squeeze_stream`,
`stream_eq`) and `Keccak.SpongeBytes.shake256_hash`.
-/
import AnonRpcTor.Proofs.Ntor3
import AnonRpcTor.Proofs.HsNtorFinish
import AnonRpcTor.Proofs.NtorKdf
import AesGcm.Proofs.CtrHost
import KeccakKmac.Proofs.Sp800185

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Ntor3

open keccak_kmac.Sponge (b8)
open AnonRpcTor.Proofs.HsNtor (oct)
open AnonRpcTor.Proofs.HsNtorFinish (ShakeHas ShakeOut shake_new_spec shake_update_spec
  shake_finalize_spec)

/-- SHAKE256 as the sponge model writes it. -/
abbrev shakeH (M : List UInt8) (n : Nat) : List UInt8 :=
  Keccak.SpongeBytes.hash 136 (b8 keccak_kmac.sponge.Domain.SHAKE) M n

theorem shake_eq (M : List UInt8) (n : Nat) : Spec.HsNtor.shake M n = shakeH M n := by
  rw [shakeH, keccak_kmac.Sponge.b8_shake, Spec.HsNtor.shake, Keccak.SpongeBytes.shake256_hash]
  rfl

theorem shakeH_take (M : List UInt8) (m n : Nat) (h : m ≤ n) :
    (shakeH M n).take m = shakeH M m := by
  rw [shakeH, shakeH, keccak_kmac.Sponge.stream_eq _ (by decide),
    keccak_kmac.Sponge.stream_eq _ (by decide)]
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp

/-- A WP statement from a continuation equation. -/
theorem wp_of_bind {α : Type} (x : Result α) (P : α → Prop)
    (h : Aeneas.Std.bind x (fun p => open Classical in if P p then ok () else fail .panic) = ok ()) :
    x ⦃ P ⦄ := by
  cases x <;> simp_all [WP.spec_ok]

/-- A squeeze from a SHAKE256 reader `k` octets in writes octets `k` onward. -/
@[step] theorem squeeze_spec (q : keccak_kmac.sponge.Squeezing 136#usize) (M : List UInt8) (k : Nat)
    (out : Slice Std.U8) (h : ShakeOut q M k) :
    keccak_kmac.sponge.Squeezing.squeeze q out ⦃ q' out' =>
      ShakeOut q' M (k + out.length) ∧ out'.length = out.length ∧
        oct out'.val = (shakeH M (k + out.length)).drop k ⦄ := by
  apply wp_of_bind
  refine keccak_kmac.Sp800185.squeeze_stream q _ M k out _ _ (by decide) (by decide) h ?_
  intro q' out' hq ho
  have hl : out'.length = out.length := by
    have := congrArg List.length ho
    have hh := keccak_kmac.Sponge.hash_len (136#usize).val (by decide)
      (b8 keccak_kmac.sponge.Domain.SHAKE) M (k + out.val.length)
    simp only [List.length_map, List.length_drop] at this
    simp only [Slice.length]; omega
  have hp : ShakeOut q' M (k + out.length) ∧ out'.length = out.length ∧
      oct out'.val = (shakeH M (k + out.length)).drop k := ⟨hq, hl, ho⟩
  simp only [WP.uncurry'_pair, hp, and_self, ↓reduceIte]

theorem t_msgkdf_eq : oct handshake.NTOR3_T_MSGKDF.val = Spec.Ntor3.t_msgkdf := by
  simp [handshake.NTOR3_T_MSGKDF, Spec.Ntor3.t_msgkdf, Spec.Ntor3.PROTOID]; decide +kernel

theorem t_msgmac_eq : oct handshake.NTOR3_T_MSGMAC.val = Spec.Ntor3.t_msgmac := by
  simp [handshake.NTOR3_T_MSGMAC, Spec.Ntor3.t_msgmac, Spec.Ntor3.PROTOID]; decide +kernel

theorem t_final_eq : oct handshake.NTOR3_T_FINAL.val = Spec.Ntor3.t_final := by
  simp [handshake.NTOR3_T_FINAL, Spec.Ntor3.t_final, Spec.Ntor3.PROTOID]; decide +kernel

/-- The keys and `MAC` prefix `message_kdf` returns for the phase-one input. -/
def MsgKdf (r : Array Std.U8 32#usize × keccak_kmac.fips202.Sha3_256) (Bx ID X B VER : List UInt8) :
    Prop :=
  let p := Spec.Ntor3.phase1 Bx ID X B VER
  oct r.1.val = p.1 ∧
    Sha3Has r.2 (Spec.Ntor3.ENCAP Spec.Ntor3.t_msgmac ++ Spec.Ntor3.ENCAP p.2 ++ ID ++ B ++ X)

/-- `message_kdf` is tor-spec's phase one: `ENC_K1` and `MAC_K1` from
`KDF(Bx | ID | X | B | PROTOID | ENCAP(VER), t_msgkdf)`, and a SHA3-256 hasher that has absorbed
`ENCAP(t_msgmac) | ENCAP(MAC_K1) | ID | B | X`, the start of
`MAC(MAC_K1, ID | B | X | ENCRYPTED_MSG, t_msgmac)`. -/
theorem message_kdf_spec (shared_b : Array Std.U8 32#usize) (relay : handshake.Ntor3Key)
    (cp : Array Std.U8 32#usize) (ver : Slice Std.U8) :
    handshake.message_kdf shared_b relay cp ver ⦃ r =>
      MsgKdf r (oct shared_b.val) (oct relay.ed_id.val) (oct cp.val) (oct relay.onion_key.val)
        (oct ver.val) ⦄ := by
  unfold handshake.message_kdf
  step*
  case hclone => simp
  have h7 := ‹oct s7.val = _›
  have h9 := ‹oct s9.val = _›
  have l7 : s7.length = 32 := by simp_all [Slice.length]
  have l9 : s9.length = 32 := by simp_all [Slice.length]
  have l6 : s6.length = 32 := by simp [Slice.length, s6_post]
  have l8 : s8.length = 32 := by simp [Slice.length, s8_post]
  have a' : oct a.val = Spec.HsNtor.htonll (oct handshake.NTOR3_T_MSGKDF.val).length := by
    rw [a_post, List.length_map]
  have a1' : oct a1.val = Spec.HsNtor.htonll (oct ver.val).length := by
    rw [a1_post, List.length_map]
  have hM : [] ++ List.map b8 s.val ++ List.map b8 handshake.NTOR3_T_MSGKDF.val ++
      List.map b8 s1.val ++ List.map b8 s2.val ++ List.map b8 s3.val ++ List.map b8 s4.val ++
      List.map b8 handshake.NTOR3_PROTOID.val ++ List.map b8 s5.val ++ List.map b8 ver.val =
      Spec.Ntor3.ENCAP Spec.Ntor3.t_msgkdf ++ (oct shared_b.val ++ oct relay.ed_id.val ++
        oct cp.val ++ oct relay.onion_key.val ++ Spec.Ntor3.PROTOID ++
        Spec.Ntor3.ENCAP (oct ver.val)) := by
    have p' : List.map b8 handshake.NTOR3_PROTOID.val = Spec.Ntor3.PROTOID := protoid_eq
    have t' : List.map b8 handshake.NTOR3_T_MSGKDF.val = Spec.Ntor3.t_msgkdf := t_msgkdf_eq
    simp only [s_post, s1_post, s2_post, s3_post, s4_post, s5_post, Array.val_to_slice]
    show [] ++ oct a.val ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ oct a1.val ++ _ = _
    rw [a', a1', t_msgkdf_eq, p', t']
    simp only [Spec.Ntor3.ENCAP, List.nil_append, List.append_assoc]
  rw [hM, l6] at h7
  rw [hM, l6, l8] at h9
  simp only [MsgKdf, Spec.Ntor3.phase1, Spec.Ntor3.KDF, shake_eq]
  have hb7 : (to_slice_mut_back s7).val = s7.val := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simpa [Slice.length] using l7)]
  have hb9 : (to_slice_mut_back1 s9).val = s9.val := by
    rw [to_slice_mut_back1_post, Array.from_slice_val _ _ (by simpa [Slice.length] using l9)]
  refine ⟨?_, ?_⟩
  · show oct (to_slice_mut_back s7).val = _
    rw [hb7, h7, shakeH_take _ _ _ (by omega)]
    simp
  · have e9 : oct s9.val = List.drop 32 (shakeH (Spec.Ntor3.ENCAP Spec.Ntor3.t_msgkdf ++
        (oct shared_b.val ++ oct relay.ed_id.val ++ oct cp.val ++ oct relay.onion_key.val ++
          Spec.Ntor3.PROTOID ++ Spec.Ntor3.ENCAP (oct ver.val))) 64) := h9
    have a2' : oct a2.val = Spec.HsNtor.htonll (oct s9.val).length := by
      rw [a2_post, s10_post, Array.val_to_slice, hb9, List.length_map]
    have m' : Spec.Ntor3.ENCAP (oct handshake.NTOR3_T_MSGMAC.val) =
        Spec.Ntor3.ENCAP Spec.Ntor3.t_msgmac := by rw [t_msgmac_eq]
    have hmac := mac5_post
    simp only [s11_post, s12_post, s13_post, s14_post, s15_post, Array.val_to_slice, hb9, m']
      at hmac
    have e11 : List.map b8 a2.val = oct a2.val := rfl
    have e9' : List.map b8 s9.val = oct s9.val := rfl
    rw [e11, a2', e9', e9] at hmac
    generalize List.drop 32 (shakeH (Spec.Ntor3.ENCAP Spec.Ntor3.t_msgkdf ++
        (oct shared_b.val ++ oct relay.ed_id.val ++ oct cp.val ++ oct relay.onion_key.val ++
          Spec.Ntor3.PROTOID ++ Spec.Ntor3.ENCAP (oct ver.val))) 64) = K at hmac ⊢
    generalize Spec.Ntor3.ENCAP Spec.Ntor3.t_msgmac = E at hmac ⊢
    rw [show Spec.Ntor3.ENCAP K = Spec.HsNtor.htonll K.length ++ K from rfl]
    simpa only [List.append_assoc] using hmac

/-- The all-zero counter block `aes256_ctr_zero_iv` starts from. -/
def zeroIv : Aead.Spec.Gcm.Block := AesGcm.GhashHash.blk (Array.repeat 16#usize 0#u8)

/-- SP 800-38A's counter-mode keystream under FIPS 197's AES-256 with key `k` from the all-zero
counter block. -/
def ks256 (k : Array Std.U8 32#usize) : Nat → UInt8 :=
  Aead.Spec.Ctr.keystream (Aead.Spec.Gcm.aesCiph Aead.Spec.Aes.aes256 (AesGcm.CtrHost.key256 k))
    zeroIv

/-- `aes256_ctr_zero_iv(key, data)` is `data` XOR AES-256-CTR keystream octets `0 ..`.
The extracted build is aarch64 with the `aes` target feature, where aes-gcm's `Engine` has only
the `Armv8` engine (`src/ctr.rs`): no portable or bitsliced CTR engine is compiled in, and
`detect` is `Engine::armv8`. `cpuHasAes = true` is the CPU having `FEAT_AES`, which a binary built
with that target feature presumes; when it is false, `aes::armv8::expand` fails its `assert!`
and the call panics (`aes256_ctr_panics`), so no keystream theorem is needed for that case. -/
@[step] theorem aes256_ctr_spec (hcpu : aes_gcm.cpuHasAes = true) (key : Array Std.U8 32#usize)
    (data : Slice Std.U8) :
    handshake.aes256_ctr_zero_iv key data ⦃ r => AesGcm.CtrMode.XorAt (ks256 key) 0 data.val r.val ⦄ := by
  unfold handshake.aes256_ctr_zero_iv
  step with AesGcm.CtrHost.new256_spec hcpu key _ as ⟨c, hc⟩
  step with AesGcm.CtrHost.apply_spec c _ _ 0 hc data as ⟨c1, d1, _hc1, hx⟩
  exact hx

/-- Without `FEAT_AES`, `aes256_ctr_zero_iv` fails its assertion (a Rust panic): `aes::armv8::expand` asserts
`available()` before it builds the key schedule. -/
theorem aes256_ctr_panics (hcpu : aes_gcm.cpuHasAes = false) (key : Array Std.U8 32#usize)
    (data : Slice Std.U8) :
    handshake.aes256_ctr_zero_iv key data = fail .assertionFailure := by
  simp [handshake.aes256_ctr_zero_iv, aes_gcm.ctr.Ctr15.new, aes_gcm.ctr.Engine.detect,
    aes_gcm.ctr.Engine.armv8, aes_gcm.ctr.Engine.key_len_is_valid, aes_gcm.aes.armv8.expand,
    aes_gcm.aes.armv8.available, hcpu, aes_gcm.ctr.AES128_ROUND_KEYS,
    aes_gcm.ctr.AES256_ROUND_KEYS, lift, massert]
  split <;> simp [bind_ok, bind_fail]

@[step] theorem extend_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ v' => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have h' : v.length + s.length ≤ Usize.max := by simpa [alloc.vec.Vec.length, Slice.length] using h
  simp only [h', ↓reduceDIte]
  step with List.clone_spec (l := s.val) (by intro x _; rfl) as ⟨l, hl, _hl⟩
  simp [hl]

@[step] theorem deref_mut_spec (v : alloc.vec.Vec Std.U8) :
    lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧
      ∀ s' : Slice Std.U8, (back s').val = s'.val ⦄ := by
  simp only [lift, alloc.vec.Vec.deref_mut, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨rfl, fun _ => rfl⟩

theorem setSlice_append {α : Type} (a b c : List α) (h : c.length = b.length) :
    (a ++ b).setSlice! a.length c = a ++ c := by
  simp [List.setSlice!, h]

/-- What `final_keys` returns: a reader of `KDF(NTOR_KEY_SEED, t_final)` past `ENC_K2`, and the
message with the relay's `ENCRYPTED_MSG` decrypted under `ENC_K2` appended. -/
def FinalKeys (r : keccak_kmac.sponge.Squeezing 136#usize × alloc.vec.Vec Std.U8)
    (seed : List UInt8) (enc message : List Std.U8) : Prop :=
  ShakeOut r.1 (Spec.Ntor3.ENCAP Spec.Ntor3.t_final ++ seed) 32 ∧
    ∃ k2 : Array Std.U8 32#usize, oct k2.val = Spec.Ntor3.KDF seed Spec.Ntor3.t_final 32 ∧
      ∃ dec, r.2.val = message ++ dec ∧ AesGcm.CtrMode.XorAt (ks256 k2) 0 enc dec

/-- `final_keys` reads `ENC_K2` from `KDF(NTOR_KEY_SEED, t_final)`, decrypts `ENCRYPTED_MSG` with
AES-256-CTR under it onto the end of `message`, and returns the reader past `ENC_K2`. `cpuHasAes = true` is the CPU having
`FEAT_AES`; when it is false, AES-256-CTR panics (`aes256_ctr_panics`), since the aarch64 `aes`
build compiles no portable or bitsliced CTR engine, so no theorem covers another engine. -/
theorem final_keys_spec (hcpu : aes_gcm.cpuHasAes = true) (seed : Array Std.U8 32#usize)
    (enc : Slice Std.U8) (message : alloc.vec.Vec Std.U8)
    (hm : message.val.length + enc.val.length ≤ Usize.max) :
    handshake.final_keys seed enc message ⦃ r => FinalKeys r (oct seed.val) enc.val message.val ⦄ := by
  unfold handshake.final_keys
  step*
  have hs4 : s4.val = message.val ++ enc.val := by simp_all
  step with AnonRpcTor.Proofs.NtorKdf.tail_mut_spec s4 message.len (by simp [Slice.length, hs4]) as
    ⟨o, tback, ho, _htb0, htb⟩
  subst ho
  simp only
  step with aes256_ctr_spec hcpu _ _ as ⟨p1, hp1⟩
  step*
  case hclone => simp
  have l2 : s2.length = 32 := by simp [Slice.length, s2_post]
  have l3 : s3.length = 32 := by rw [reader1_post1, l2]
  have hM : [] ++ List.map b8 s.val ++ List.map b8 handshake.NTOR3_T_FINAL.val ++
      List.map b8 s1.val = Spec.Ntor3.ENCAP Spec.Ntor3.t_final ++ oct seed.val := by
    have t' : List.map b8 handshake.NTOR3_T_FINAL.val = Spec.Ntor3.t_final := t_final_eq
    simp only [s_post, s1_post, Array.val_to_slice]
    show [] ++ oct a.val ++ _ ++ _ = _
    have a' : oct a.val = Spec.HsNtor.htonll (oct handshake.NTOR3_T_FINAL.val).length := by
      rw [a_post, List.length_map]
    rw [a', t', t_final_eq]
    simp only [Spec.Ntor3.ENCAP, List.nil_append, List.append_assoc]
  rw [hM, l2] at reader1_post reader1_post2
  have hb3 : (to_slice_mut_back s3).val = s3.val := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simpa [Slice.length] using l3)]
  refine ⟨reader1_post, to_slice_mut_back s3, ?_, p1.val, ?_, ?_⟩
  · show oct (to_slice_mut_back s3).val = _
    rw [hb3, reader1_post2, Spec.Ntor3.KDF, shake_eq]
    simp
  · have hd : (s4.drop message.len).val = enc.val := by
      simp [Slice.drop, hs4, alloc.vec.Vec.len]
    rw [hd] at hp1
    have hl : p1.val.length = enc.val.length := hp1.1
    show (deref_mut_back (tback (some p1))).val = _
    rw [s4_post1, htb, hs4]
    have : (message.len).val = message.val.length := by simp [alloc.vec.Vec.len]
    rw [this, setSlice_append _ _ _ hl]
  · have hd : (s4.drop message.len).val = enc.val := by
      simp [Slice.drop, hs4, alloc.vec.Vec.len]
    rw [hd] at hp1
    exact hp1

/-- `secret_input` for the client's state, its `VER` and the relay's `Y`. -/
def secret3 (self : handshake.Ntor3Client) (ver Y : List UInt8) : List UInt8 :=
  Spec.Ntor3.secretInput (Spec.HsNtor.EXP Y (oct self.secret.val)) (oct self.shared_b.val)
    (oct self.relay.ed_id.val) (oct self.relay.onion_key.val) (oct self.public.val) Y ver

/-- The client's check of the relay's `Y | AUTH | ENCRYPTED_MSG`: `AUTH = H(auth_input, t_auth)`
and both shared secrets contributory. -/
def Accept3 (self : handshake.Ntor3Client) (ver reply : List UInt8) : Prop :=
  let Y := reply.take 32
  (reply.drop 32).take 32 = Spec.Ntor3.H (Spec.Ntor3.authInput
      (Spec.Ntor3.H (secret3 self ver Y) Spec.Ntor3.t_verify) (oct self.relay.ed_id.val)
      (oct self.relay.onion_key.val) Y (oct self.public.val) (oct self.message_mac.val)
      (reply.drop 64)) Spec.Ntor3.t_auth ∧
    Spec.HsNtor.contributory (Spec.HsNtor.EXP Y (oct self.secret.val)) ∧
    Spec.HsNtor.contributory (oct self.shared_b.val)

instance (self : handshake.Ntor3Client) (ver reply : List UInt8) :
    Decidable (Accept3 self ver reply) := by
  unfold Accept3; infer_instance

/-- `NTOR_KEY_SEED = H(secret_input, t_key_seed)`. -/
def keySeed3 (self : handshake.Ntor3Client) (ver reply : List UInt8) : List UInt8 :=
  Spec.Ntor3.H (secret3 self ver (reply.take 32)) Spec.Ntor3.t_key_seed

/-- A `finish` result is the specification's: on `Ok`, `final_keys` of `NTOR_KEY_SEED`; each
refusal with `message` untouched. -/
def Matches3 (self : handshake.Ntor3Client) (ver reply : Slice Std.U8)
    (message : alloc.vec.Vec Std.U8)
    (r : core.result.Result (keccak_kmac.sponge.Squeezing 136#usize) handshake.HandshakeError ×
      alloc.vec.Vec Std.U8) : Prop :=
  if reply.length < 64 then r = (.Err .Malformed, message)
  else if 256 < reply.length - 64 then r = (.Err .MessageTooLong, message)
  else if Accept3 self (oct ver.val) (oct reply.val) then
    ∃ q, r.1 = .Ok q ∧ FinalKeys (q, r.2) (keySeed3 self (oct ver.val) (oct reply.val))
      (reply.val.drop 64) message.val
  else r = (.Err .Refused, message)

/-- `Ntor3Client::finish` is tor-spec's ntor v3 client (section 5.1.4.3): `Ok` exactly when
`AUTH` checks and both shared secrets are contributory, and then `final_keys` of
`NTOR_KEY_SEED`; otherwise the refusal, `message` untouched. The bound on `message` is
`Vec::extend_from_slice` staying within `usize`. `cpuHasAes = true` is the CPU having
`FEAT_AES`; when it is false, AES-256-CTR panics (`aes256_ctr_panics`), since the aarch64 `aes`
build compiles no portable or bitsliced CTR engine, so no theorem covers another engine. -/
theorem finish_spec (hcpu : aes_gcm.cpuHasAes = true) (self : handshake.Ntor3Client)
    (reply ver : Slice Std.U8) (message : alloc.vec.Vec Std.U8)
    (hm : message.val.length + 256 ≤ Usize.max) :
    handshake.Ntor3Client.finish self reply ver message ⦃ r => Matches3 self ver reply message r ⦄ := by
  unfold handshake.Ntor3Client.finish
  obtain ⟨g, hg⟩ := Ntor.prims.guard
  simp only [hg, bind_ok, wire.Reader.new]
  step with array_spec 32#usize { rest := reply } as ⟨r, rd, hok, herr⟩
  by_cases h1 : reply.length < 32
  · obtain ⟨rfl, -⟩ := herr h1
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      handshake.Ntor3Client.finish.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedHandshakeError.call_once,
      Matches3, show reply.length < 64 by omega]
  obtain ⟨Y, rfl, hY, hrd⟩ := hok (by omega)
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with array_spec 32#usize rd as ⟨r2, rd2, hok2, herr2⟩
  have hl : rd.rest.length = reply.length - 32 := by
    simp only [Slice.length, hrd, List.length_drop]
  by_cases h2 : reply.length < 64
  · obtain ⟨rfl, -⟩ := herr2 (by omega)
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      handshake.Ntor3Client.finish.closure_1.Insts.CoreOpsFunctionFnOnceTupleTruncatedHandshakeError.call_once,
      Matches3, h2]
  obtain ⟨AU, rfl, hAU, hrd2⟩ := hok2 (by omega)
  simp only [bind_ok]
  step with rest_spec rd2 as ⟨enc, rd3, henc, _hrd3⟩
  have hencv : enc.val = reply.val.drop 64 := by
    rw [henc, hrd2, hrd, List.drop_drop]
  have hencl : enc.length = reply.length - 64 := by
    simp only [Slice.length, hencv, List.length_drop]
  have hmax : handshake.NTOR3_MESSAGE_MAX = 256#usize := by unfold handshake.NTOR3_MESSAGE_MAX; rfl
  rw [hmax]
  by_cases h3 : 256 < reply.length - 64
  · have h3' : enc.len > 256#usize := by scalar_tac
    simp only [h3', ↓reduceIte, WP.spec_ok, Matches3, h2, h3]
  have h3' : ¬ enc.len > 256#usize := by scalar_tac
  simp only [h3', ↓reduceIte]
  step with x25519_spec self.secret Y as ⟨sy, hsy⟩
  step with secret_hash_spec self handshake.NTOR3_T_KEY_SEED sy Y ver as ⟨ks, hks⟩
  step with secret_hash_spec self handshake.NTOR3_T_VERIFY sy Y ver as ⟨v, hv⟩
  step with auth_hash_spec self v Y enc as ⟨e, he⟩
  step with macs_equal_spec e AU as ⟨c, hc⟩
  step with is_contributory_spec sy as ⟨c1, hc1⟩
  step with _root_.ct_choice.and_spec c c1 _ _ hc (Ntor.ch_isChoice hc1) as ⟨c2, hc2⟩
  step with is_contributory_spec self.shared_b as ⟨c3, hc3⟩
  step with _root_.ct_choice.and_spec c2 c3 _ _ hc2 (Ntor.ch_isChoice hc3) as ⟨okay, hokay⟩
  step with _root_.ct_choice.to_bool_spec okay _ hokay as ⟨b, hb⟩
  have hYo : oct Y.val = (oct reply.val).take 32 := by simp only [oct, hY, List.map_take]
  have hAUo : oct AU.val = ((oct reply.val).drop 32).take 32 := by
    simp only [oct, hAU, hrd, List.map_take, List.map_drop]
  have henco : oct enc.val = (oct reply.val).drop 64 := by
    simp only [oct, hencv, List.map_drop]
  have hsyo : oct sy.val = Spec.HsNtor.EXP ((oct reply.val).take 32) (oct self.secret.val) := by
    rw [← hYo]; exact hsy
  have hsec : Spec.Ntor3.secretInput (oct sy.val) (oct self.shared_b.val)
      (oct self.relay.ed_id.val) (oct self.relay.onion_key.val) (oct self.public.val)
      (oct Y.val) (oct ver.val) = secret3 self (oct ver.val) ((oct reply.val).take 32) := by
    rw [secret3, hsyo, hYo]
  have hkso : oct ks.val = keySeed3 self (oct ver.val) (oct reply.val) := by
    rw [hks, hsec, t_key_seed_eq]; rfl
  have hvo : oct v.val = Spec.Ntor3.H (secret3 self (oct ver.val) ((oct reply.val).take 32))
      Spec.Ntor3.t_verify := by
    rw [hv, hsec, t_verify_eq]
  have hmac : e = AU ↔ ((oct reply.val).drop 32).take 32 = Spec.Ntor3.H (Spec.Ntor3.authInput
      (Spec.Ntor3.H (secret3 self (oct ver.val) ((oct reply.val).take 32)) Spec.Ntor3.t_verify)
      (oct self.relay.ed_id.val) (oct self.relay.onion_key.val) ((oct reply.val).take 32)
      (oct self.public.val) (oct self.message_mac.val) ((oct reply.val).drop 64))
      Spec.Ntor3.t_auth := by
    rw [← hAUo, ← hvo, ← hYo, ← henco, ← he]
    constructor
    · intro h; rw [h]
    · intro h
      have hi : Function.Injective b8 := Sha2Hmac.HmacP.w8_injective
      exact Std.Array.ext e AU (List.map_injective_iff.mpr hi
        (show List.map b8 e.val = List.map b8 AU.val from h.symm))
  have hacc : b = decide (Accept3 self (oct ver.val) (oct reply.val)) := by
    rw [hb]
    unfold Accept3
    simp only [HsNtorFinish.contributory_iff, ← hsyo, hmac, Bool.decide_and, Bool.and_assoc]
  rw [hacc]
  by_cases hA : Accept3 self (oct ver.val) (oct reply.val)
  · simp only [hA, decide_true, ↓reduceIte]
    step with final_keys_spec hcpu ks enc message
      (by have : enc.val.length = enc.length := rfl; omega) as ⟨q, m1, hfk⟩
    simp only [Matches3, h2, h3, hA, ↓reduceIte]
    refine ⟨q, rfl, ?_⟩
    rw [← hkso, ← hencv]
    exact hfk
  · simp only [hA, decide_false, Bool.false_eq_true, ↓reduceIte, Matches3, h2, h3, WP.spec_ok]

end AnonRpcTor.Proofs.Ntor3
