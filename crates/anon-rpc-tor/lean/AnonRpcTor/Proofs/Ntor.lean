/-
`handshake.rs`'s ntor client against tor-spec's ntor handshake (`Spec.Ntor`). The facts the
proofs take from sha2-hmac and the `dit` guard are collected in `Prims`, and `prims` proves them
from sha2-hmac's `Sha2Hmac.C256.lawful256` and the guard's definition.
-/
import AnonRpcTor.Funs
import AnonRpcTor.Proofs.AuthPrims
import AnonRpcTor.Proofs.Wire
import AnonRpcTor.Spec.Ntor
import Sha2Hmac.Proofs.Common
import Sha2Hmac.Proofs.Inst256

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Ntor

open Sha2Hmac Sha2Hmac.HmacP

/-- The octets of an extracted byte list. -/
abbrev oct (l : List Std.U8) : List UInt8 := l.map w8

/-- The tor extraction's SHA-256 `HashFunction` instance. -/
abbrev inst := anon_rpc_tor.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328

/-- The tor extraction's HMAC-SHA-256 state. -/
abbrev Mac := _root_.sha2_hmac.hmac.Hmac _root_.sha2_hmac.sha256.Sha256 (Array Std.U8 32#usize)
  (Array Std.U32 8#usize)

/-- What the ntor proofs use of sha2-hmac and the `dit` guard: `HA K m mac` says `mac` is HMAC
keyed with `K` that has absorbed `m`, and `finalize` returns FIPS 198-1's HMAC-SHA-256. -/
structure Prims where
  HA : List Std.U8 → List Std.U8 → Mac → Prop
  new : ∀ key : Slice Std.U8, anon_rpc_tor.sha2_hmac.hmac.Hmac.new inst key ⦃ mac => HA key.val [] mac ⦄
  update : ∀ K m mac (d : Slice Std.U8), HA K m mac → m.length + d.length < 2 ^ 63 →
    anon_rpc_tor.sha2_hmac.hmac.Hmac.update inst mac d ⦃ mac' => HA K (m ++ d.val) mac' ⦄
  finalize : ∀ K m mac, HA K m mac → m.length < 2 ^ 63 →
    anon_rpc_tor.sha2_hmac.hmac.Hmac.finalize inst mac ⦃ t =>
      oct t.val = hmacL Sha2.Spec.HashFunction.sha256 (oct K) (oct m) ⦄
  guard : ∃ g, anon_rpc_tor.ecc_field.dit.dit_state.Guard.set = ok g

/-- Tor's SHA-256 instance is sha2-hmac's once `toLib` restores the two trait defaults. -/
theorem inst_toLib :
    inst.toLib = _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328 :=
  rfl

/-- `Prims` holds: sha2-hmac's HMAC over its lawful SHA-256 instance, and the guard is `ok ()`. -/
def prims : Prims where
  HA K m mac := HAbs Sha2.Spec.HashFunction.sha256
    (fun m h => Sha2Hmac.C256.PAbs Sha2.Spec.Sha256.H0_256 m h.engine)
    (Sha2Hmac.C256.KS Sha2.Spec.Sha256.H0_256) K m mac
  new key := by
    show _root_.sha2_hmac.hmac.Hmac.new inst.toLib key ⦃ _ ⦄
    rw [inst_toLib]; exact Sha2Hmac.HmacP.new_spec Sha2Hmac.C256.lawful256 key
  update K m mac d h hb := by
    show _root_.sha2_hmac.hmac.Hmac.update inst.toLib mac d ⦃ _ ⦄
    rw [inst_toLib]; exact Sha2Hmac.HmacP.update_spec Sha2Hmac.C256.lawful256 K m mac d h hb
  finalize K m mac h hb := by
    show _root_.sha2_hmac.hmac.Hmac.finalize inst.toLib mac ⦃ _ ⦄
    rw [inst_toLib]; exact Sha2Hmac.HmacP.finalize_spec Sha2Hmac.C256.lawful256 K m mac h hb
  guard := ⟨(), rfl⟩

theorem u8_len {n : Std.Usize} (a : Array Std.U8 n) : a.to_slice.length = n.val := by
  simp [Slice.length]

/-- `secret_mac` is `H(secret_input, key)` with
`secret_input = EXP(Y,x) | EXP(B,x) | ID | B | X | Y | PROTOID`. -/
theorem secret_mac_spec (P : Prims) (self : handshake.NtorClient) (key : Slice Std.U8)
    (sy sb sk : Array Std.U8 32#usize) :
    handshake.NtorClient.secret_mac self key sy sb sk ⦃ t =>
      oct t.val = hmacL Sha2.Spec.HashFunction.sha256 (oct key.val)
        (oct (sy.val ++ sb.val ++ self.relay.rsa_id.val ++ self.relay.onion_key.val ++
          self.public.val ++ sk.val ++ handshake.NTOR_PROTOID.val)) ⦄ := by
  unfold handshake.NtorClient.secret_mac
  have hp : handshake.NTOR_PROTOID.length = 24 := by
    simp [handshake.NTOR_PROTOID, Slice.length]
  simp only [lift, bind_ok]
  step with P.new key as ⟨m0, h0⟩
  step with P.update _ _ _ sy.to_slice h0 (by simp [Slice.length]) as ⟨m1, h1⟩
  step with P.update _ _ _ sb.to_slice h1 (by simp [Slice.length]) as ⟨m2, h2⟩
  step with P.update _ _ _ self.relay.rsa_id.to_slice h2 (by simp [Slice.length]) as ⟨m3, h3⟩
  step with P.update _ _ _ self.relay.onion_key.to_slice h3 (by simp [Slice.length]) as ⟨m4, h4⟩
  step with P.update _ _ _ self.public.to_slice h4 (by simp [Slice.length]) as ⟨m5, h5⟩
  step with P.update _ _ _ sk.to_slice h5 (by simp [Slice.length]) as ⟨m6, h6⟩
  step with P.update _ _ _ handshake.NTOR_PROTOID h6 (by simp [Slice.length] at hp ⊢; omega)
    as ⟨m7, h7⟩
  apply WP.spec_mono (P.finalize _ _ _ h7 (by simp [Slice.length] at hp ⊢; omega))
  intro t ht
  rw [ht]
  simp [List.append_assoc]

/-- `auth_mac` is `H(auth_input, t_mac)` with
`auth_input = verify | ID | B | Y | X | PROTOID | "Server"`. -/
theorem auth_mac_spec (P : Prims) (self : handshake.NtorClient) (verify sk : Array Std.U8 32#usize) :
    handshake.NtorClient.auth_mac self verify sk ⦃ t =>
      oct t.val = hmacL Sha2.Spec.HashFunction.sha256 (oct handshake.NTOR_T_MAC.val)
        (oct (verify.val ++ self.relay.rsa_id.val ++ self.relay.onion_key.val ++ sk.val ++
          self.public.val ++ handshake.NTOR_PROTOID.val ++
          [83#u8, 101#u8, 114#u8, 118#u8, 101#u8, 114#u8])) ⦄ := by
  unfold handshake.NtorClient.auth_mac
  have hp : handshake.NTOR_PROTOID.length = 24 := by
    simp [handshake.NTOR_PROTOID, Slice.length]
  simp only [lift, bind_ok]
  step with P.new _ as ⟨m0, h0⟩
  step with P.update _ _ _ verify.to_slice h0 (by simp [Slice.length]) as ⟨m1, h1⟩
  step with P.update _ _ _ self.relay.rsa_id.to_slice h1 (by simp [Slice.length]) as ⟨m2, h2⟩
  step with P.update _ _ _ self.relay.onion_key.to_slice h2 (by simp [Slice.length]) as ⟨m3, h3⟩
  step with P.update _ _ _ sk.to_slice h3 (by simp [Slice.length]) as ⟨m4, h4⟩
  step with P.update _ _ _ self.public.to_slice h4 (by simp [Slice.length]) as ⟨m5, h5⟩
  step with P.update _ _ _ handshake.NTOR_PROTOID h5 (by simp [Slice.length] at hp ⊢; omega)
    as ⟨m6, h6⟩
  step with P.update _ _ _ (Array.make 6#usize [83#u8, 101#u8, 114#u8, 118#u8, 101#u8, 114#u8]).to_slice
    h6 (by simp [Slice.length] at hp ⊢; omega) as ⟨m7, h7⟩
  apply WP.spec_mono (P.finalize _ _ _ h7 (by simp [Slice.length] at hp ⊢; omega))
  intro t ht
  rw [ht]
  simp [List.append_assoc]

/-! ## The specification's terms -/

open AnonRpcTor.Spec.Ntor in
theorem H_eq (x t : List UInt8) :
    H x t = hmacL Sha2.Spec.HashFunction.sha256 t x := by
  unfold H toBA
  rw [show (⟨t.toArray⟩ : ByteArray) = Model.bytes t from rfl,
    show (⟨x.toArray⟩ : ByteArray) = Model.bytes x from rfl,
    hmac_eq _ (by decide) Sha2Hmac.C256.i256_hash_len]
  simp [Model.bytes]

theorem t_key_eq : oct handshake.NTOR_T_KEY.val = Spec.Ntor.t_key := by
  simp [handshake.NTOR_T_KEY, Spec.Ntor.t_key, Spec.Ntor.PROTOID]; decide +kernel

theorem t_verify_eq : oct handshake.NTOR_T_VERIFY.val = Spec.Ntor.t_verify := by
  simp [handshake.NTOR_T_VERIFY, Spec.Ntor.t_verify, Spec.Ntor.PROTOID]; decide +kernel

theorem t_mac_eq : oct handshake.NTOR_T_MAC.val = Spec.Ntor.t_mac := by
  simp [handshake.NTOR_T_MAC, Spec.Ntor.t_mac, Spec.Ntor.PROTOID]; decide +kernel

theorem m_expand_eq : oct handshake.NTOR_M_EXPAND.val = Spec.Ntor.m_expand := by
  simp [handshake.NTOR_M_EXPAND, Spec.Ntor.m_expand, Spec.Ntor.PROTOID]; decide +kernel

theorem protoid_eq : oct handshake.NTOR_PROTOID.val = Spec.Ntor.PROTOID := by
  simp [handshake.NTOR_PROTOID, Spec.Ntor.PROTOID]; decide +kernel

theorem server_eq : oct [83#u8, 101#u8, 114#u8, 118#u8, 101#u8, 114#u8] = Spec.Ntor.SERVER := by
  simp [Spec.Ntor.SERVER]; decide +kernel

/-- A mask choice is a ct-choice flag. -/
theorem ch_isChoice {c : _root_.ct_choice.choice.Choice} {P : Prop} [Decidable P]
    (h : ecc_25519.Ch c P) : _root_.ct_choice.IsChoice c (decide P) := by
  obtain ⟨hm, hp⟩ := h
  unfold _root_.ct_choice.IsChoice _root_.ct_choice.maskOf
  rcases ecc_25519.mask_cases hm with h0 | h1
  · have : ¬P := fun p => (hp.mpr p) h0
    simp [this, h0]
  · have : P := hp.mp (by rw [h1]; decide)
    simp [this, h1]

theorem contributory_iff (s : Array Std.U8 32#usize) :
    (∃ k < 32, (s.val.getD k 0#u8).val ≠ 0) ↔ Spec.Ntor.contributory (oct s.val) := by
  unfold Spec.Ntor.contributory
  have hl : s.val.length = 32 := by simp
  constructor
  · rintro ⟨k, hk, hne⟩
    refine ⟨w8 (s.val[k]'(by omega)), List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega)] at hne
    intro h0
    apply hne
    have := congrArg UInt8.toNat h0
    rw [w8_toNat] at this
    simpa using this
  · rintro ⟨b, hb, hne⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    refine ⟨k, by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    intro h0
    apply hne
    apply UInt8.toNat_inj.mp
    rw [w8_toNat]; simpa using h0

/-! ## `finish` -/

theorem array_ok (N : Std.Usize) (r : wire.Reader) (h : N.val ≤ r.rest.length) :
    wire.Reader.array N r = ok (.Ok (Array.make N (r.rest.val.take N.val)
      (by simp only [List.length_take]; scalar_tac)),
      { rest := .from (r.rest.val.drop N.val) (by scalar_tac) }) := by
  unfold wire.Reader.array core.slice.Slice.split_first_chunk
  simp [h, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

theorem array_err (N : Std.Usize) (r : wire.Reader) (h : r.rest.length < N.val) :
    wire.Reader.array N r = ok (.Err (), r) := by
  unfold wire.Reader.array core.slice.Slice.split_first_chunk
  simp [show ¬ N.val ≤ r.rest.length by omega, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

open Spec.Ntor in
/-- The reply is accepted: `AUTH` is right and neither shared secret is all zeros. -/
def Accept (self : handshake.NtorClient) (reply : List UInt8) : Prop :=
  let x := oct self.secret.val
  let ID := oct self.relay.rsa_id.val
  let B := oct self.relay.onion_key.val
  let X := oct self.public.val
  let Y := reply.take 32
  let si := secretInput x ID B X Y
  (reply.drop 32).take 32 = H (authInput (H si t_verify) ID B X Y) t_mac ∧
    contributory (EXP Y x) ∧ contributory (EXP B x)

instance (self : handshake.NtorClient) (r : List UInt8) : Decidable (Accept self r) := by
  unfold Accept; infer_instance

open Spec.Ntor in
/-- `KEY_SEED` of the reply. -/
def keySeed (self : handshake.NtorClient) (reply : List UInt8) : List UInt8 :=
  H (secretInput (oct self.secret.val) (oct self.relay.rsa_id.val) (oct self.relay.onion_key.val)
    (oct self.public.val) (reply.take 32)) t_key

/-- `finish` up to the key expansion: a short reply is `Malformed`, a reply whose `AUTH` is
wrong or whose shared secrets are not contributory is `Refused` with `out` untouched, and an
accepted one is the expansion of `KEY_SEED`. -/
theorem finish_core (P : Prims) (self : handshake.NtorClient) (reply out : Slice Std.U8)
    (Q : core.result.Result Unit handshake.HandshakeError × Slice Std.U8 → Prop)
    (hm : reply.length < 64 → Q (.Err .Malformed, out))
    (hr : 64 ≤ reply.length → ¬ Accept self (oct reply.val) → Q (.Err .Refused, out))
    (ha : 64 ≤ reply.length → Accept self (oct reply.val) → ∀ ks : Array Std.U8 32#usize,
      oct ks.val = keySeed self (oct reply.val) →
      handshake.hkdf_expand_sha256 ks handshake.NTOR_M_EXPAND out ⦃ Q ⦄) :
    handshake.NtorClient.finish self reply out ⦃ Q ⦄ := by
  obtain ⟨g, hg⟩ := P.guard
  unfold handshake.NtorClient.finish
  simp only [hg, bind_ok, wire.Reader.new]
  step with array_spec 32#usize { rest := reply } as ⟨r, rd, hok, herr⟩
  by_cases h1 : reply.length < 32
  · obtain ⟨rfl, -⟩ := herr h1
    simpa [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      handshake.NtorClient.finish.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedHandshakeError.call_once]
      using hm (by omega)
  obtain ⟨Y, rfl, hY, hrd⟩ := hok (by omega)
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with array_spec 32#usize rd as ⟨r2, rd2, hok2, herr2⟩
  have hl : rd.rest.length = reply.length - 32 := by
    simp only [Slice.length, hrd, List.length_drop]
  by_cases h2 : reply.length < 64
  · obtain ⟨rfl, -⟩ := herr2 (by omega)
    simpa [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      handshake.NtorClient.finish.closure_1.Insts.CoreOpsFunctionFnOnceTupleTruncatedHandshakeError.call_once]
      using hm h2
  obtain ⟨AU, rfl, hAU, -⟩ := hok2 (by omega)
  simp only [bind_ok]
  step with x25519_spec self.secret Y as ⟨sy, hsy⟩
  step with x25519_spec self.secret self.relay.onion_key as ⟨sb, hsb⟩
  step with secret_mac_spec P self handshake.NTOR_T_KEY sy sb Y as ⟨ks, hks⟩
  step with secret_mac_spec P self handshake.NTOR_T_VERIFY sy sb Y as ⟨v, hv⟩
  step with auth_mac_spec P self v Y as ⟨e, he⟩
  step with macs_equal_spec e AU as ⟨c, hc⟩
  step with is_contributory_spec sy as ⟨c1, hc1⟩
  step with _root_.ct_choice.and_spec c c1 _ _ hc (ch_isChoice hc1) as ⟨c2, hc2⟩
  step with is_contributory_spec sb as ⟨c3, hc3⟩
  step with _root_.ct_choice.and_spec c2 c3 _ _ hc2 (ch_isChoice hc3) as ⟨okay, hokay⟩
  step with _root_.ct_choice.to_bool_spec okay _ hokay as ⟨b, hb⟩
  have hYo : oct Y.val = (oct reply.val).take 32 := by simp only [oct, hY, List.map_take]
  have hAUo : oct AU.val = ((oct reply.val).drop 32).take 32 := by
    simp only [oct, hAU, hrd, List.map_take, List.map_drop]
  have hsyo : oct sy.val = Spec.Ntor.EXP ((oct reply.val).take 32) (oct self.secret.val) := by
    rw [← hYo]; exact hsy
  have hsbo : oct sb.val = Spec.Ntor.EXP (oct self.relay.onion_key.val) (oct self.secret.val) := hsb
  have hkso : oct ks.val = keySeed self (oct reply.val) := by
    rw [hks, keySeed, H_eq, t_key_eq]
    simp only [Spec.Ntor.secretInput, List.map_append, hsyo, hsbo, hYo, protoid_eq]
  have hvo : oct v.val = Spec.Ntor.H (Spec.Ntor.secretInput (oct self.secret.val)
      (oct self.relay.rsa_id.val) (oct self.relay.onion_key.val) (oct self.public.val)
      ((oct reply.val).take 32)) Spec.Ntor.t_verify := by
    rw [hv, H_eq, t_verify_eq]
    simp only [Spec.Ntor.secretInput, List.map_append, hsyo, hsbo, hYo, protoid_eq]
  have heo : oct e.val = Spec.Ntor.H (Spec.Ntor.authInput (oct v.val) (oct self.relay.rsa_id.val)
      (oct self.relay.onion_key.val) (oct self.public.val) ((oct reply.val).take 32))
      Spec.Ntor.t_mac := by
    rw [he, H_eq, t_mac_eq]
    simp only [Spec.Ntor.authInput, List.map_append, hYo, protoid_eq, server_eq]
  have hmac : e = AU ↔ ((oct reply.val).drop 32).take 32 = Spec.Ntor.H (Spec.Ntor.authInput
      (Spec.Ntor.H (Spec.Ntor.secretInput (oct self.secret.val) (oct self.relay.rsa_id.val)
        (oct self.relay.onion_key.val) (oct self.public.val) ((oct reply.val).take 32))
        Spec.Ntor.t_verify) (oct self.relay.rsa_id.val) (oct self.relay.onion_key.val)
      (oct self.public.val) ((oct reply.val).take 32)) Spec.Ntor.t_mac := by
    rw [← hAUo, ← hvo, ← heo]
    constructor
    · intro h; rw [h]
    · intro h
      exact Std.Array.ext e AU (List.map_injective_iff.mpr w8_injective
        (show List.map w8 e.val = List.map w8 AU.val from h.symm))
  have hbA : b = decide (Accept self (oct reply.val)) := by
    rw [hb]
    unfold Accept
    simp only [contributory_iff, ← hsyo, ← hsbo, hmac, Bool.decide_and, Bool.and_assoc]
  rw [hbA]
  by_cases hA : Accept self (oct reply.val)
  · simp only [hA, decide_true, ↓reduceIte]
    exact ha (by omega) hA ks hkso
  · simp only [hA, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact hr (by omega) hA

/-! ## `start` -/

/-- `start` keeps the secret, makes `X = EXP(G, x)` and sends the onionskin `ID | B | X`. -/
theorem start_spec (P : Prims) (relay : handshake.NtorKey) (entropy : Array Std.U8 32#usize) :
    handshake.NtorClient.start relay entropy ⦃ r =>
      r.1.relay = relay ∧ r.1.secret = entropy ∧
      oct r.1.public.val = Ecc.Spec.X25519.x25519Base (oct entropy.val) ∧
      oct r.2.val = Spec.Ntor.onionskin (oct entropy.val) (oct relay.rsa_id.val)
        (oct relay.onion_key.val) ⦄ := by
  obtain ⟨g, hg⟩ := P.guard
  unfold handshake.NtorClient.start
  simp only [hg, bind_ok]
  step with x25519_base_spec entropy as ⟨pub, hpub⟩
  simp [core.slice.Slice.split_at_mut, core.slice.Slice.copy_from_slice, Array.to_slice_mut,
    Array.to_slice, lift, handshake.RSA_ID_LEN, handshake.KEY_LEN, Slice.length, Slice.len,
    Array.from_slice, Spec.Ntor.onionskin]
  exact hpub

end AnonRpcTor.Proofs.Ntor
