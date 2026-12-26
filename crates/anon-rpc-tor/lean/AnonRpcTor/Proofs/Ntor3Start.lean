/-
`Ntor3Client::start` against tor-spec section 5.1.4.3 (ntor-v3, `Spec.Ntor3`): the client's
`X = X25519_base(x)` and `Bx = X25519(x, B)`, and the onionskin `ID | B | X | ENCRYPTED_MSG | MAC`
with `ENC_K1` and `MAC_K1` from `message_kdf_spec`. Composed with `finish_spec`, the relay's
answer is checked against `EXP(B, x)`.
-/
import AnonRpcTor.Proofs.Ntor3Finish

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Ntor3

open keccak_kmac.Sponge (b8)
open AnonRpcTor.Proofs.HsNtor (oct)

/-- What `start` returns for the relay's `ID` and `B`, the client's `x`, `MESSAGE` and `VER`:
`MessageTooLong` past 256 octets with the onionskin untouched; otherwise a client holding `x`,
`X = X25519_base(x)` and `Bx = X25519(x, B)`, and the onionskin with
`ID | B | X | ENCRYPTED_MSG | MAC` appended, where `ENCRYPTED_MSG` is `MESSAGE` under AES-256-CTR
with `ENC_K1` and `MAC = MAC(MAC_K1, ID | B | X | ENCRYPTED_MSG, t_msgmac)`. -/
def StartOk (relay : handshake.Ntor3Key) (x : Array Std.U8 32#usize) (message ver : Slice Std.U8)
    (onionskin : alloc.vec.Vec Std.U8)
    (r : core.result.Result handshake.Ntor3Client handshake.HandshakeError ×
      alloc.vec.Vec Std.U8) : Prop :=
  if 256 < message.length then r = (.Err .MessageTooLong, onionskin)
  else
    let ID := oct relay.ed_id.val
    let B := oct relay.onion_key.val
    let X := Ecc.Spec.X25519.x25519Base (oct x.val)
    let p := Spec.Ntor3.phase1 (Spec.HsNtor.EXP B (oct x.val)) ID X B (oct ver.val)
    ∃ c, r.1 = .Ok c ∧ c.relay = relay ∧ c.secret = x ∧ oct c.public.val = X ∧
      oct c.shared_b.val = Spec.HsNtor.EXP B (oct x.val) ∧
      ∃ (k1 : Array Std.U8 32#usize) (enc : List Std.U8), oct k1.val = p.1 ∧
        AesGcm.CtrMode.XorAt (ks256 k1) 0 message.val enc ∧
        oct c.message_mac.val = Spec.Ntor3.MAC p.2 (ID ++ B ++ X ++ oct enc) Spec.Ntor3.t_msgmac ∧
        r.2.val = onionskin.val ++ relay.ed_id.val ++ relay.onion_key.val ++ c.public.val ++ enc ++
          c.message_mac.val

theorem len32 (a : Array Std.U8 32#usize) : a.val.length = 32 := by simp

/-- `Ntor3Client::start` is tor-spec's ntor-v3 client start (section 5.1.4.3). The bound on the
onionskin is `Vec::extend_from_slice` staying within `usize`. `cpuHasAes = true` is the CPU having
`FEAT_AES`; when it is false, AES-256-CTR panics (`aes256_ctr_panics`), since the aarch64 `aes`
build compiles no portable or bitsliced CTR engine, so no theorem covers another engine. -/
theorem start_spec (hcpu : aes_gcm.cpuHasAes = true) (relay : handshake.Ntor3Key)
    (x : Array Std.U8 32#usize) (message ver : Slice Std.U8) (onionskin : alloc.vec.Vec Std.U8)
    (hm : onionskin.val.length + 384 ≤ Usize.max) :
    handshake.Ntor3Client.start relay x message ver onionskin ⦃ r =>
      StartOk relay x message ver onionskin r ⦄ := by
  unfold handshake.Ntor3Client.start
  obtain ⟨g, hg⟩ := Ntor.prims.guard
  simp only [hg, bind_ok]
  have hmax : handshake.NTOR3_MESSAGE_MAX = 256#usize := by unfold handshake.NTOR3_MESSAGE_MAX; rfl
  rw [hmax]
  by_cases h3 : 256 < message.length
  · have h3' : Slice.len message > 256#usize := by scalar_tac
    simp only [h3', ↓reduceIte, WP.spec_ok, StartOk, h3]
  have h3' : ¬ Slice.len message > 256#usize := by scalar_tac
  simp only [h3', ↓reduceIte]
  step with x25519_base_spec x as ⟨pub, hpub⟩
  step with x25519_spec x relay.onion_key as ⟨sb, hsb⟩
  step with message_kdf_spec sb relay pub ver as ⟨ek, mac, hkdf⟩
  have hml : message.val.length ≤ 256 := by
    have : message.val.length = message.length := rfl; omega
  step as ⟨t0, ht0⟩
  subst ht0
  step with extend_spec onionskin relay.ed_id.to_slice (by simp; omega) as ⟨o1, ho1⟩
  step as ⟨t1, ht1⟩
  subst ht1
  step with extend_spec o1 relay.onion_key.to_slice (by simp [ho1]; omega) as ⟨o2, ho2⟩
  step as ⟨t2, ht2⟩
  subst ht2
  step with extend_spec o2 pub.to_slice (by simp [ho2, ho1]; omega) as ⟨o3, ho3⟩
  step with extend_spec o3 message (by simp [ho3, ho2, ho1] ; omega) as ⟨o4, ho4⟩
  step with deref_mut_spec o4 as ⟨s3, dback, hs3, hdback⟩
  have hs3v : s3.val = o3.val ++ message.val := by rw [hs3, ho4]
  step with AnonRpcTor.Proofs.NtorKdf.tail_mut_spec s3 o3.len
    (by simp [Slice.length, hs3v, alloc.vec.Vec.len]) as ⟨o, tback, ho, _htb0, htb⟩
  subst ho
  simp only
  step with aes256_ctr_spec hcpu ek _ as ⟨enc, henc⟩
  have ho3l : o3.val.length = onionskin.val.length + 96 := by simp [ho3, ho2, ho1]
  have hd : (s3.drop o3.len).val = message.val := by
    simp [Slice.drop, hs3v, alloc.vec.Vec.len]
  rw [hd] at henc
  have hel : enc.val.length = message.val.length := henc.1
  obtain ⟨hk1, hmac0⟩ := hkdf
  step with sha3_update_spec mac _ enc hmac0 as ⟨m1, hm1⟩
  step with sha3_finalize_spec m1 _ hm1 as ⟨mm, hmm⟩
  step as ⟨t5, ht5⟩
  subst ht5
  have hv6 : (dback (tback (some enc))).val = o3.val ++ enc.val := by
    rw [hdback, htb, hs3v]
    have : (o3.len).val = o3.val.length := by simp [alloc.vec.Vec.len]
    rw [this, setSlice_append _ _ _ hel]
  step with extend_spec (dback (tback (some enc))) mm.to_slice
    (by simp [hv6, ho3l, hel] ; omega) as ⟨o6, ho6⟩
  have hk : handshake.KEY_LEN = 32#usize := by unfold handshake.KEY_LEN; rfl
  have he : handshake.ED_ID_LEN = 32#usize := by unfold handshake.ED_ID_LEN; rfl
  have hmc : handshake.NTOR3_MAC_LEN = 32#usize := by unfold handshake.NTOR3_MAC_LEN; rfl
  simp only [hk, he, hmc]
  have ho6l : o6.val.length = onionskin.val.length + 128 + message.val.length := by
    simp [ho6, hv6, ho3l, hel]; omega
  step*
  have hsbo : oct sb.val = Spec.HsNtor.EXP (oct relay.onion_key.val) (oct x.val) := hsb
  have hpubo : oct pub.val = Ecc.Spec.X25519.x25519Base (oct x.val) := hpub
  simp only [StartOk, h3, ↓reduceIte]
  refine ⟨_, rfl, rfl, rfl, hpubo, hsbo, ek, enc.val, ?_, henc, ?_, ?_⟩
  · rw [← hsbo, ← hpubo]; exact hk1
  · show List.map b8 mm.val = _
    rw [hmm, hsbo, hpubo]
    simp only [Spec.Ntor3.MAC, Spec.Ntor3.H, Spec.HsNtor.sha3, Spec.HsNtor.ba, List.append_assoc]
  · rw [ho6, hv6, ho3, ho2, ho1]
    simp only [Array.val_to_slice, List.append_assoc]

/-- `secret_input` from the client's `x`, the relay's `ID` and `B`, `VER` and `Y`:
`Yx | Bx | ID | B | X | Y | PROTOID | ENCAP(VER)` with `Bx = EXP(B, x)` and `X = X25519_base(x)`. -/
def secretS (x ID B ver Y : List UInt8) : List UInt8 :=
  Spec.Ntor3.secretInput (Spec.HsNtor.EXP Y x) (Spec.HsNtor.EXP B x) ID B
    (Ecc.Spec.X25519.x25519Base x) Y ver

/-- The client's check of `Y | AUTH | ENCRYPTED_MSG`, from `x`, `ID`, `B`, its `MAC` and `VER`. -/
def Accept3S (x ID B mac ver reply : List UInt8) : Prop :=
  let Y := reply.take 32
  (reply.drop 32).take 32 = Spec.Ntor3.H (Spec.Ntor3.authInput
      (Spec.Ntor3.H (secretS x ID B ver Y) Spec.Ntor3.t_verify) ID B Y
      (Ecc.Spec.X25519.x25519Base x) mac (reply.drop 64)) Spec.Ntor3.t_auth ∧
    Spec.HsNtor.contributory (Spec.HsNtor.EXP Y x) ∧
    Spec.HsNtor.contributory (Spec.HsNtor.EXP B x)

instance (x ID B mac ver reply : List UInt8) : Decidable (Accept3S x ID B mac ver reply) := by
  unfold Accept3S; infer_instance

/-- `finish`'s result for a client `start` made from `x` for the relay `ID`, `B`. -/
def Matches3S (relay : handshake.Ntor3Key) (x mac : Array Std.U8 32#usize)
    (ver reply : Slice Std.U8) (message : alloc.vec.Vec Std.U8)
    (r : core.result.Result (keccak_kmac.sponge.Squeezing 136#usize) handshake.HandshakeError ×
      alloc.vec.Vec Std.U8) : Prop :=
  if reply.length < 64 then r = (.Err .Malformed, message)
  else if 256 < reply.length - 64 then r = (.Err .MessageTooLong, message)
  else if Accept3S (oct x.val) (oct relay.ed_id.val) (oct relay.onion_key.val) (oct mac.val)
      (oct ver.val) (oct reply.val) then
    ∃ q, r.1 = .Ok q ∧ FinalKeys (q, r.2) (Spec.Ntor3.H (secretS (oct x.val) (oct relay.ed_id.val)
      (oct relay.onion_key.val) (oct ver.val) ((oct reply.val).take 32)) Spec.Ntor3.t_key_seed)
      (reply.val.drop 64) message.val
  else r = (.Err .Refused, message)

/-- With the client `start` returns, `finish`'s `Bx` is `EXP(B, x)` and its `X` is
`X25519_base(x)`. `cpuHasAes = true` is the CPU having
`FEAT_AES`; when it is false, AES-256-CTR panics (`aes256_ctr_panics`), since the aarch64 `aes`
build compiles no portable or bitsliced CTR engine, so no theorem covers another engine. -/
theorem finish_after_start (hcpu : aes_gcm.cpuHasAes = true) (relay : handshake.Ntor3Key)
    (x : Array Std.U8 32#usize) (msg ver : Slice Std.U8) (onionskin : alloc.vec.Vec Std.U8)
    (hm : onionskin.val.length + 384 ≤ Usize.max) (c : handshake.Ntor3Client)
    (sk : alloc.vec.Vec Std.U8)
    (hs : handshake.Ntor3Client.start relay x msg ver onionskin = ok (.Ok c, sk))
    (reply ver' : Slice Std.U8) (message : alloc.vec.Vec Std.U8)
    (hm' : message.val.length + 256 ≤ Usize.max) :
    handshake.Ntor3Client.finish c reply ver' message ⦃ r =>
      Matches3S relay x c.message_mac ver' reply message r ⦄ := by
  have h := start_spec hcpu relay x msg ver onionskin hm
  rw [hs, WP.spec_ok] at h
  unfold StartOk at h
  split at h
  · simp at h
  obtain ⟨c', hc, hrel, hsec, hpub, hsb, -⟩ := h
  simp only [core.result.Result.Ok.injEq] at hc
  subst hc
  apply WP.spec_mono (finish_spec hcpu c reply ver' message hm')
  intro r hr
  have hsecret : ∀ Y, secret3 c (oct ver'.val) Y =
      secretS (oct x.val) (oct relay.ed_id.val) (oct relay.onion_key.val) (oct ver'.val) Y := by
    intro Y
    rw [secret3, secretS, hpub, hsb, hsec, hrel]
  have hacc : Accept3 c (oct ver'.val) (oct reply.val) ↔ Accept3S (oct x.val)
      (oct relay.ed_id.val) (oct relay.onion_key.val) (oct c.message_mac.val) (oct ver'.val)
      (oct reply.val) := by
    unfold Accept3 Accept3S
    dsimp only
    rw [hsecret, hpub, hsb, hsec, hrel]
  unfold Matches3 at hr
  unfold Matches3S
  rw [keySeed3, hsecret] at hr
  simp only [hacc] at hr
  exact hr

end AnonRpcTor.Proofs.Ntor3
