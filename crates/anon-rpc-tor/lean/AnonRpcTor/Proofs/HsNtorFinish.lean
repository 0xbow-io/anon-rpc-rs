/-
`HsNtorSent::finish` against rend-spec-v3's client side of NTOR-WITH-EXTRA-DATA (section 3.3,
`Spec.HsNtor.clientFinish`). SHAKE256 comes from keccak-kmac's sponge theorems
(`keccak_kmac.Sponge.new_spec`, `absorb_api`, `finalize_api`).
-/
import AnonRpcTor.Proofs.HsNtor
import AnonRpcTor.Proofs.Ntor
import AnonRpcTor.Proofs.Wire

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.HsNtorFinish

open keccak_kmac.Sponge (b8)
open AnonRpcTor.Spec AnonRpcTor.Proofs
open AnonRpcTor.Proofs.HsNtor (oct secret_mac_spec auth_mac_spec t_hsenc_eq t_hsverify_eq
  t_hsmac_eq m_hsexpand_eq)

/-- What a SHAKE256 hasher has absorbed. -/
def ShakeHas (s : keccak_kmac.fips202.Shake256) (M : List UInt8) : Prop :=
  keccak_kmac.Sponge.Absorbed (R := 136#usize) s M

/-- `q` reads SHAKE256 of `M`, `k` octets in. -/
def ShakeOut (q : keccak_kmac.sponge.Squeezing 136#usize) (M : List UInt8) (k : Nat) : Prop :=
  keccak_kmac.Sponge.Squeezed q (Keccak.SpongeBytes.pad 136 (b8 keccak_kmac.sponge.Domain.SHAKE)
    (Keccak.SpongeBytes.absorb 136 (keccak_kmac.Sponge.zeroL, 0) M)) k

@[step] theorem shake_new_spec : keccak_kmac.fips202.Shake256.new ⦃ s => ShakeHas s [] ⦄ := by
  obtain ⟨s, hs, ha⟩ := keccak_kmac.Sponge.new_spec 136#usize (by decide)
    (keccak_kmac.Sponge.rate_valid _ (by decide) (by decide) (by decide))
  unfold keccak_kmac.fips202.Shake256.new
  rw [hs, bind_ok, WP.spec_ok]
  exact ha

@[step] theorem shake_update_spec (s : keccak_kmac.fips202.Shake256) (M : List UInt8)
    (d : Slice Std.U8) (h : ShakeHas s M) :
    keccak_kmac.fips202.Shake256.update s d ⦃ s' => ShakeHas s' (M ++ d.val.map b8) ⦄ := by
  obtain ⟨s', hs', ha⟩ := keccak_kmac.Sponge.absorb_api (R := 136#usize) s M d (by decide) h
  unfold keccak_kmac.fips202.Shake256.update
  rw [hs', bind_ok, WP.spec_ok]
  exact ha

@[step] theorem shake_finalize_spec (s : keccak_kmac.fips202.Shake256) (M : List UInt8)
    (h : ShakeHas s M) :
    keccak_kmac.fips202.Shake256.finalize s ⦃ q => ShakeOut q M 0 ⦄ := by
  obtain ⟨q, hq, hs⟩ := keccak_kmac.Sponge.finalize_api (R := 136#usize) s M
    keccak_kmac.sponge.Domain.SHAKE (by decide) h
  unfold keccak_kmac.fips202.Shake256.finalize
  rw [hq, WP.spec_ok]
  exact hs

theorem contributory_iff (s : Array Std.U8 32#usize) :
    (∃ k < 32, (s.val.getD k 0#u8).val ≠ 0) ↔ Spec.HsNtor.contributory (oct s.val) :=
  Ntor.contributory_iff s

/-- A `finish` result is the specification's: on `Ok`, a reader of SHAKE256 of the
specification's input, unread; each refusal as the specification's. -/
def Matches : Except Spec.HsNtor.Refusal (List UInt8) →
    core.result.Result (keccak_kmac.sponge.Squeezing 136#usize) onion.ntor.NtorError → Prop
  | .ok M, .Ok q => ShakeOut q M 0
  | .error .malformed, r => r = .Err .Malformed
  | .error .refused, r => r = .Err .Refused
  | _, _ => False

theorem fill_ok (s : Slice Std.U8) : core.slice.Slice.fill core.clone.CloneU8 s 0#u8 ⦃ _ => True ⦄ := by
  apply WP.spec_mono (core.slice.Slice.fill.spec _ s 0#u8 (by simp [core.clone.CloneU8]))
  intro _ _; trivial

/-- `HsNtorSent::finish` is rend-spec-v3's client finish: `Ok` exactly when `AUTH` checks and
both shared secrets are contributory, and then a reader of
SHAKE256(`NTOR_KEY_SEED | m_hsexpand`); otherwise the specification's refusal. -/
theorem finish_spec (self : onion.ntor.HsNtorSent) (reply : Slice Std.U8) :
    onion.ntor.HsNtorSent.finish self reply ⦃ r =>
      Matches (Spec.HsNtor.clientFinish (oct self.client.secret.val) (oct self.client.public.val)
        (oct self.client.service.auth_key.val) (oct self.client.service.enc_key.val)
        (oct reply.val)) r ⦄ := by
  unfold onion.ntor.HsNtorSent.finish
  obtain ⟨g, hg⟩ := Ntor.prims.guard
  simp only [hg, bind_ok, wire.Reader.new]
  step with array_spec 32#usize { rest := reply } as ⟨r, rd, hok, herr⟩
  have hrl : (oct reply.val).length = reply.length := by simp [Slice.length]
  by_cases h1 : reply.length < 32
  · obtain ⟨rfl, -⟩ := herr h1
    have : reply.val.length < 64 := by have : reply.val.length = reply.length := rfl; omega
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      onion.ntor.HsNtorSent.finish.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedNtorError.call_once,
      Spec.HsNtor.clientFinish, Matches, this]
  obtain ⟨Y, rfl, hY, hrd⟩ := hok (by omega)
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with array_spec 32#usize rd as ⟨r2, rd2, hok2, herr2⟩
  have hl : rd.rest.length = reply.length - 32 := by
    simp only [Slice.length, hrd, List.length_drop]
  by_cases h2 : reply.length < 64
  · obtain ⟨rfl, -⟩ := herr2 (by omega)
    have : reply.val.length < 64 := h2
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      onion.ntor.HsNtorSent.finish.closure_1.Insts.CoreOpsFunctionFnOnceTupleTruncatedNtorError.call_once,
      Spec.HsNtor.clientFinish, Matches, this]
  obtain ⟨AU, rfl, hAU, -⟩ := hok2 (by omega)
  simp only [bind_ok]
  step with x25519_spec self.client.secret Y as ⟨sy, hsy⟩
  step with x25519_spec self.client.secret self.client.service.enc_key as ⟨sb, hsb⟩
  step with secret_mac_spec self.client sy sb Y onion.ntor.T_HSENC as ⟨ks, hks⟩
  step with secret_mac_spec self.client sy sb Y onion.ntor.T_HSVERIFY as ⟨v, hv⟩
  step with auth_mac_spec self.client v Y as ⟨e, he⟩
  step with macs_equal_spec e AU as ⟨c, hc⟩
  step with is_contributory_spec sy as ⟨c1, hc1⟩
  step with _root_.ct_choice.and_spec c c1 _ _ hc (Ntor.ch_isChoice hc1) as ⟨c2, hc2⟩
  step with is_contributory_spec sb as ⟨c3, hc3⟩
  step with _root_.ct_choice.and_spec c2 c3 _ _ hc2 (Ntor.ch_isChoice hc3) as ⟨okay, hokay⟩
  simp only [lift, bind_ok]
  simp only [Array.to_slice_mut]
  step with fill_ok
  step with fill_ok
  step with _root_.ct_choice.to_bool_spec okay _ hokay as ⟨b, hb⟩
  have hYo : oct Y.val = (oct reply.val).take 32 := by simp only [oct, hY, List.map_take]
  have hAUo : oct AU.val = ((oct reply.val).drop 32).take 32 := by
    simp only [oct, hAU, hrd, List.map_take, List.map_drop]
  have hsyo : oct sy.val = Spec.HsNtor.EXP ((oct reply.val).take 32)
      (oct self.client.secret.val) := by rw [← hYo]; exact hsy
  have hsbo : oct sb.val = Spec.HsNtor.EXP (oct self.client.service.enc_key.val)
      (oct self.client.secret.val) := hsb
  have hrs : oct sy.val ++ oct sb.val ++ oct self.client.service.auth_key.val ++
      oct self.client.service.enc_key.val ++ oct self.client.public.val ++ oct Y.val ++
      Spec.HsNtor.PROTOID = Spec.HsNtor.rendSecret (oct self.client.secret.val)
        (oct self.client.public.val) (oct self.client.service.auth_key.val)
        (oct self.client.service.enc_key.val) ((oct reply.val).take 32) := by
    rw [Spec.HsNtor.rendSecret, hsyo, hsbo, hYo]
  have hkso : oct ks.val = Spec.HsNtor.keySeed (oct self.client.secret.val)
      (oct self.client.public.val) (oct self.client.service.auth_key.val)
      (oct self.client.service.enc_key.val) ((oct reply.val).take 32) := by
    rw [hks, hrs, t_hsenc_eq]; rfl
  have hvo : oct v.val = Spec.HsNtor.MAC (Spec.HsNtor.rendSecret (oct self.client.secret.val)
      (oct self.client.public.val) (oct self.client.service.auth_key.val)
      (oct self.client.service.enc_key.val) ((oct reply.val).take 32)) Spec.HsNtor.t_hsverify := by
    rw [hv, hrs, t_hsverify_eq]
  have hmac : e = AU ↔ ((oct reply.val).drop 32).take 32 = Spec.HsNtor.MAC
      (Spec.HsNtor.MAC (Spec.HsNtor.rendSecret (oct self.client.secret.val)
        (oct self.client.public.val) (oct self.client.service.auth_key.val)
        (oct self.client.service.enc_key.val) ((oct reply.val).take 32)) Spec.HsNtor.t_hsverify ++
        oct self.client.service.auth_key.val ++ oct self.client.service.enc_key.val ++
        (oct reply.val).take 32 ++ oct self.client.public.val ++ Spec.HsNtor.PROTOID ++
        Spec.HsNtor.SERVER) Spec.HsNtor.t_hsmac := by
    rw [← hAUo, ← hvo, ← hYo, ← he]
    constructor
    · intro h; rw [h]
    · intro h
      have hi : Function.Injective b8 := Sha2Hmac.HmacP.w8_injective
      exact Std.Array.ext e AU (List.map_injective_iff.mpr hi
        (show List.map b8 e.val = List.map b8 AU.val from h.symm))
  have hacc : b = decide (Spec.HsNtor.accept (oct self.client.secret.val)
      (oct self.client.public.val) (oct self.client.service.auth_key.val)
      (oct self.client.service.enc_key.val) (oct reply.val)) := by
    rw [hb]
    unfold Spec.HsNtor.accept
    simp only [contributory_iff, ← hsyo, ← hsbo, hmac, Bool.decide_and, Bool.and_assoc]
  have hlen : ¬ (oct reply.val).length < 64 := by
    have : reply.val.length = reply.length := rfl
    simp only [oct, List.length_map]; omega
  rw [hacc]
  by_cases hA : Spec.HsNtor.accept (oct self.client.secret.val)
      (oct self.client.public.val) (oct self.client.service.auth_key.val)
      (oct self.client.service.enc_key.val) (oct reply.val)
  · simp only [hA, decide_true, ↓reduceIte]
    step with shake_new_spec as ⟨k0, h0⟩
    step with shake_update_spec _ _ ks.to_slice h0 as ⟨k1, h1⟩
    step with shake_update_spec _ _ onion.ntor.M_HSEXPAND h1 as ⟨k2, h2⟩
    step with fill_ok
    step with shake_finalize_spec _ _ h2 as ⟨q, hq⟩
    simp only [Spec.HsNtor.clientFinish, hlen, hA, ↓reduceIte, Matches]
    have e1 : [] ++ ks.to_slice.val.map b8 ++ onion.ntor.M_HSEXPAND.val.map b8 =
        Spec.HsNtor.keySeed (oct self.client.secret.val) (oct self.client.public.val)
          (oct self.client.service.auth_key.val) (oct self.client.service.enc_key.val)
          ((oct reply.val).take 32) ++ Spec.HsNtor.m_hsexpand := by
      rw [List.nil_append, Array.val_to_slice, ← hkso, ← m_hsexpand_eq]
    rw [← e1]; exact hq
  · simp only [hA, decide_false, Bool.false_eq_true, ↓reduceIte]
    step with fill_ok
    simp only [Spec.HsNtor.clientFinish, hlen, hA, ↓reduceIte, Matches]

/-- rend-spec-v3's `MAC(key, message)` as the code computes it: `keyed(key)`, then the message
in two updates, then SHA3-256. -/
theorem keyed_mac_spec (key m1 m2 : Slice Std.U8) :
    (do
      let h ← onion.ntor.keyed key
      let h1 ← keccak_kmac.fips202.Sha3_256.update h m1
      let h2 ← keccak_kmac.fips202.Sha3_256.update h1 m2
      keccak_kmac.fips202.Sha3_256.finalize h2) ⦃ out =>
      oct out.val = Spec.HsNtor.MAC (oct key.val) (oct m1.val ++ oct m2.val) ⦄ := by
  step with HsNtor.keyed_spec key as ⟨h, hh⟩
  step with sha3_update_spec _ _ m1 hh as ⟨h1, hh1⟩
  step with sha3_update_spec _ _ m2 hh1 as ⟨h2, hh2⟩
  apply WP.spec_mono (sha3_finalize_spec _ _ hh2)
  intro out hout
  show List.map b8 out.val = _
  rw [hout, Spec.HsNtor.MAC, Spec.HsNtor.sha3, Spec.HsNtor.ba, List.length_map]
  simp only [oct, List.append_assoc]

end AnonRpcTor.Proofs.HsNtorFinish
