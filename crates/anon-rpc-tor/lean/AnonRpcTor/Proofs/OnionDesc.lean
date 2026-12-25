/-
`Layer::decrypt` (`src/onion/desc.rs`) against rend-spec-v3's layer decryption
(`Spec.OnionDesc.decrypt`, section 2.5.3 of the v3 descriptor format). The SHAKE-256 KDF and the
SHA3-256 MAC run through keccak-kmac's own sponge theorems (`keccak_kmac.Sponge`), and the MAC
comparison is ct-choice's `ct_eq` (`ct_choice.slice_ct_difference_spec`). The Rust checks the MAC
before it deciphers. `decrypt_spec` proves the result is none exactly when the specification
refuses, and the deciphered octets otherwise, for any AES-256-CTR cipher that meets `DescIface`.
`decrypt_aes_spec` instantiates `DescIface` with aes-gcm's own `Ctr15::new` and `Ctr::apply`
theorems (`AesGcm.CtrHost`), so the keystream is AES-256-CTR (NIST SP 800-38A section 6.5,
`Spec.OnionDesc.aesKs`). Its only premise is aes-gcm's platform hypothesis `cpuHasAes = true`,
the premise of `AesGcm.CtrHost.new256_spec`. When it is false no other engine runs: this build of
aes-gcm (aarch64 with the `aes` target feature) extracts only the Armv8 counter engine
(`Engine::detect` is `Engine::armv8`), with no portable or bitsliced fallback for `Ctr`, so aes-gcm
has no counter-mode theorem for that case. `ctr15_new_no_aes` proves `Ctr15::new` then panics on
its key-expansion assertion, so `Layer::decrypt` panics wherever the MAC matches.
-/
import AnonRpcTor.Proofs.OnionChecksum
import AnonRpcTor.Proofs.AuthPrims
import AnonRpcTor.Spec.OnionDesc
import AnonRpcTor.Proofs.OnionDescSpec
import AesGcm.Proofs.CtrHost

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.OnionDesc

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1 AnonRpcTor.Proofs AnonRpcTor.Proofs.OnionAddress
open AnonRpcTor.Proofs.OnionChecksum

/-- What the layer needs of AES-256-CTR: `Cs c S` says the cipher `c` is at the stream `S`, and
`ks key iv p` is keystream octet `p` for a key and IV. -/
structure DescIface where
  ks : List Nat → List Nat → Nat → Nat
  Cs : aes_gcm.ctr.Ctr 15#usize → Stream → Prop
  ctr_new : ∀ (k : Std.Array Std.U8 32#usize) (iv : Std.Array Std.U8 16#usize),
    aes_gcm.ctr.Ctr15.new k iv ⦃ c => Cs c { key := ks (nats k.val) (nats iv.val), pos := 0 } ⦄
  apply : ∀ c S (s : Slice Std.U8), Cs c S →
    aes_gcm.ctr.Ctr.apply c s ⦃ r => nats r.2.val = (S.apply (nats s.val)).1 ⦄

variable (I : DescIface)

@[step] theorem split_last_chunk_spec {T : Type} (N : Std.Usize) (s : Slice T)
    (h : N.val ≤ s.length) :
    core.slice.Slice.split_last_chunk N s ⦃ r => ∃ p : Slice T × Array T N,
      r = some p ∧ p.1.val = s.val.take (s.length - N.val) ∧
        p.2.val = s.val.drop (s.length - N.val) ⦄ := by
  unfold core.slice.Slice.split_last_chunk
  rw [dif_pos h]
  exact (WP.spec_ok _).mpr ⟨_, rfl, by simp, by simp [Array.make]⟩

theorem split_last_chunk_none {T : Type} (N : Std.Usize) (s : Slice T) (h : ¬ N.val ≤ s.length) :
    core.slice.Slice.split_last_chunk N s ⦃ r => r = none ⦄ := by
  unfold core.slice.Slice.split_last_chunk
  rw [dif_neg h]
  exact (WP.spec_ok _).mpr rfl

theorem shake_length (m : List Nat) (n : Nat) : (OnionDesc.shake256 m n).length = n := by
  unfold OnionDesc.shake256
  rw [Keccak.SpongeBytes.shake256_hash, keccak_kmac.Sponge.stream_eq 136 (by decide)]
  simp only [List.length_map, List.length_ofFn]

/-- SHAKE-256 is an output stream: a shorter output is a prefix of a longer one. -/
theorem shake_take (m : List Nat) (n N : Nat) (h : n ≤ N) :
    OnionDesc.shake256 m n = (OnionDesc.shake256 m N).take n := by
  unfold OnionDesc.shake256
  rw [Keccak.SpongeBytes.shake256_hash, Keccak.SpongeBytes.shake256_hash,
    keccak_kmac.Sponge.stream_eq 136 (by decide), keccak_kmac.Sponge.stream_eq 136 (by decide),
    ← List.map_take]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take]; omega
  · intro i h1 h2; simp only [List.getElem_ofFn, List.getElem_take]

theorem map_b8 (l : List Std.U8) : l.map keccak_kmac.Sponge.b8 = (nats l).map UInt8.ofNat := by
  simp only [nats, List.map_map]
  exact List.map_congr_left (fun x _ => b8_eq x)

/-- keccak-kmac's SHA3-256 output as the specification's octets. -/
theorem nats_sha3 (ex L : List Std.U8)
    (h : ex.map keccak_kmac.Sponge.b8 =
      (Keccak.Spec.Bytes.sha3_256 ⟨(L.map keccak_kmac.Sponge.b8).toArray⟩).data.toList) :
    nats ex = OnionAddress.sha3_256 (nats L) := by
  unfold OnionAddress.sha3_256
  rw [← map_b8, ← h]
  simp only [nats, List.map_map]
  exact List.map_congr_left (fun x _ => (b8_toNat x).symm)

theorem nats_append (l m : List Std.U8) : nats (l ++ m) = nats l ++ nats m := by
  simp [nats]

theorem be8 (a : Std.Array Std.U8 8#usize) (x : Std.U64)
    (h : a.val = List.map (UScalar.mk (ty := .U8)) x.bv.toBEBytes) : nats a.val = beBytes 8 x.val := by
  rw [← u64_to_be x, h]
  simp only [core.num.U64.to_be_bytes, Array.from_val]

/-- Zeroing a key copy (`<[u8]>::fill`) never fails, so the code after it runs. -/
theorem fill_u8_bind {α : Type} (s : Slice Std.U8) (v : Std.U8) (r : Result α) :
    (do let _ ← core.slice.Slice.fill core.clone.CloneU8 s v; r) = r := by
  have h := core.slice.Slice.fill.spec core.clone.CloneU8 s v (by simp [core.clone.CloneU8])
  revert h
  cases core.slice.Slice.fill core.clone.CloneU8 s v <;>
    simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

theorem u8_distinguishes :
    ct_choice.Distinguishes (anon_rpc_tor.ctEqOf anon_rpc_tor.U8.Insts.Ct_choiceTraitsCtEq) := by
  intro a b
  exact ct_choice.u8_ct_difference_spec a b

/-- The MAC comparison: ct-choice's `ct_eq` on two octet slices, true exactly when they are equal. -/
@[step] theorem ct_eq_slice_spec (a b : Slice Std.U8) :
    anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default
      (anon_rpc_tor.Slice.Insts.Ct_choiceTraitsCtEq anon_rpc_tor.U8.Insts.Ct_choiceTraitsCtEq) a b
      ⦃ c => ct_choice.IsChoice c (decide (a = b)) ⦄ := by
  unfold anon_rpc_tor.ct_choice.traits.CtEq.ct_eq.default
  show (Bind.bind (_root_.ct_choice.Slice.Insts.Ct_choiceTraitsCtEq.ct_difference
    (anon_rpc_tor.ctEqOf anon_rpc_tor.U8.Insts.Ct_choiceTraitsCtEq) a b) _) ⦃ c => _ ⦄
  step with ct_choice.slice_ct_difference_spec _ u8_distinguishes a b as ⟨d, hd⟩
  step with ct_choice.from_zero_spec d as ⟨c, hc⟩
  unfold ct_choice.Differs at hd
  have : (d.val == 0) = decide (a = b) := by
    by_cases h : a = b <;> simp [h, hd]
  rw [← this]; exact hc

/-! ### SHAKE-256: keccak-kmac's hasher -/

/-- The SHAKE-256 hasher `k` has absorbed the octets `m`. -/
def Sk (k : _root_.keccak_kmac.fips202.Shake256) (m : List Nat) : Prop :=
  _root_.keccak_kmac.Sponge.Absorbed (R := 136#usize) k (m.map UInt8.ofNat)

/-- `z` has squeezed `p` octets of SHAKE-256 of `m`. -/
def Sq (z : _root_.keccak_kmac.sponge.Squeezing 136#usize) (m : List Nat) (p : Nat) : Prop :=
  _root_.keccak_kmac.Sponge.Squeezed z (Keccak.SpongeBytes.pad 136 0x1f
    (Keccak.SpongeBytes.absorb 136 (_root_.keccak_kmac.Sponge.zeroL, 0) (m.map UInt8.ofNat))) p

theorem shake_ofFn (m : List Nat) (n : Nat) : OnionDesc.shake256 m n =
    (List.ofFn fun j : Fin n => _root_.keccak_kmac.Sponge.sqByte 136 (Keccak.SpongeBytes.pad 136 0x1f
      (Keccak.SpongeBytes.absorb 136 (_root_.keccak_kmac.Sponge.zeroL, 0) (m.map UInt8.ofNat))) 0 j).map
      (·.toNat) := by
  unfold OnionDesc.shake256
  rw [Keccak.SpongeBytes.shake256_hash, _root_.keccak_kmac.Sponge.stream_eq 136 (by decide)]

@[step] theorem shake_new_spec : _root_.keccak_kmac.fips202.Shake256.new ⦃ k => Sk k [] ⦄ := by
  obtain ⟨s, hs, ha⟩ := _root_.keccak_kmac.Sponge.new_spec 136#usize (by decide)
    (_root_.keccak_kmac.Sponge.rate_valid _ (by decide) (by decide) (by decide))
  unfold _root_.keccak_kmac.fips202.Shake256.new
  rw [hs, bind_ok, WP.spec_ok]
  exact ha

@[step] theorem shake_update_spec (k : _root_.keccak_kmac.fips202.Shake256) (m : List Nat)
    (d : Slice Std.U8) (h : Sk k m) :
    _root_.keccak_kmac.fips202.Shake256.update k d ⦃ k' => Sk k' (m ++ nats d.val) ⦄ := by
  obtain ⟨s', hs', ha⟩ := _root_.keccak_kmac.Sponge.absorb_api k _ d (by decide) h
  unfold _root_.keccak_kmac.fips202.Shake256.update
  rw [hs', bind_ok, WP.spec_ok]
  unfold Sk
  rw [List.map_append, ← map_b8]
  exact ha

@[step] theorem shake_finalize_spec (k : _root_.keccak_kmac.fips202.Shake256) (m : List Nat)
    (h : Sk k m) : _root_.keccak_kmac.fips202.Shake256.finalize k ⦃ z => Sq z m 0 ⦄ := by
  obtain ⟨q, hq, hs⟩ := _root_.keccak_kmac.Sponge.finalize_api k _
    _root_.keccak_kmac.sponge.Domain.SHAKE (by decide) h
  unfold _root_.keccak_kmac.fips202.Shake256.finalize
  rw [hq, WP.spec_ok]
  unfold Sq
  rw [← _root_.keccak_kmac.Sponge.b8_shake]
  exact hs

/-- `squeeze` writes the next octets of SHAKE-256's output stream. -/
@[step] theorem shake_squeeze_spec (z : _root_.keccak_kmac.sponge.Squeezing 136#usize) (m : List Nat)
    (p : Nat) (out : Slice Std.U8) (h : Sq z m p) :
    _root_.keccak_kmac.sponge.Squeezing.squeeze z out ⦃ r =>
      Sq r.1 m (p + out.length) ∧ nats r.2.val = (OnionDesc.shake256 m (p + out.length)).drop p ⦄ := by
  let P : _root_.keccak_kmac.sponge.Squeezing 136#usize × Slice Std.U8 → Prop := fun r =>
    Sq r.1 m (p + out.length) ∧ nats r.2.val = (OnionDesc.shake256 m (p + out.length)).drop p
  have key := _root_.keccak_kmac.Sponge.squeeze_then z _ p out
    (fun x => ok (@decide (P x) (Classical.propDecidable _))) (ok true) (by decide) (by decide) h
    (fun q' out' hl hq hb => by
      refine congrArg ok (@decide_eq_true _ (Classical.propDecidable _) ⟨hq, ?_⟩)
      rw [shake_ofFn, ← List.map_drop]
      apply List.ext_getElem
      · simp [nats, hl, Slice.length]
      · intro j h1 h2
        have hj : j < out.val.length := by simp [nats] at h1; omega
        have e := hb j hj
        rw [getElem!_pos out'.val j (by omega)] at e
        simp only [nats, List.getElem_map, List.getElem_drop, List.getElem_ofFn]
        rw [← b8_toNat, e]; rfl)
  cases hs : _root_.keccak_kmac.sponge.Squeezing.squeeze z out with
  | ret v =>
    have hs' : _root_.keccak_kmac.sponge.Squeezing.squeeze z out = ok v := hs
    rw [hs', bind_ok] at key
    rw [← hs, hs', WP.spec_ok]
    exact @of_decide_eq_true _ (Classical.propDecidable _) (Result.ok_injective key)
  | vis e k => rw [hs, bind_vis] at key; exact absurd key vis_not_ok
  | div => rw [hs, bind_div] at key; exact absurd key div_not_ok

theorem decrypt_spec (self : onion.desc.Layer) (data constant : Slice Std.U8) :
    onion.desc.Layer.decrypt self data constant ⦃ r =>
      r.map (fun v => nats v.val) = OnionDesc.decrypt I.ks (nats self.blinded_key.val)
        (nats self.subcredential.val) self.revision.val (nats constant.val) (nats data.val) ⦄ := by
  unfold onion.desc.Layer.decrypt
  by_cases h16 : 16 ≤ data.length
  · step with split_first_chunk_spec
    subst o_post
    obtain ⟨salt, rest⟩ := p
    dsimp only at o_post1 o_post2
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_eq, bind_ok]
    by_cases h48 : 48 ≤ data.length
    · step with split_last_chunk_spec
      · subst r_post
        obtain ⟨ct, mac⟩ := p
        dsimp only at r_post1 r_post2
        simp only [bind_tc_eq, bind_ok]
        have hnew := shake_new_spec
        have hupd := shake_update_spec
        have hfin := shake_finalize_spec
        have hsq := shake_squeeze_spec
        step with hnew as ⟨kdf, hk⟩
        step
        step with hupd _ _ _ hk as ⟨kdf1, hk1⟩
        step
        step with hupd _ _ _ hk1 as ⟨kdf2, hk2⟩
        step
        step
        step with hupd _ _ _ hk2 as ⟨kdf3, hk3⟩
        step
        step with hupd _ _ _ hk3 as ⟨kdf4, hk4⟩
        step with hupd _ _ _ hk4 as ⟨kdf5, hk5⟩
        step with hfin _ _ hk5 as ⟨z, hz⟩
        step
        step with hsq _ _ _ _ hz as ⟨z1, s5, hz1, hs5⟩
        step
        step with hsq _ _ _ _ hz1 as ⟨z2, s7, hz2, hs7⟩
        step
        step with hsq _ _ _ _ hz2 as ⟨z3, s9, hz3, hs9⟩
        step with sha3_new_spec as ⟨h0, hh0⟩
        step
        step
        step with sha3_update_spec _ _ _ hh0 as ⟨h1, hh1⟩
        step
        step with sha3_update_spec _ _ _ hh1 as ⟨h2, hh2⟩
        step
        step
        step with sha3_update_spec _ _ _ hh2 as ⟨h3, hh3⟩
        step
        step with sha3_update_spec _ _ _ hh3 as ⟨h4, hh4⟩
        step with sha3_update_spec _ _ _ hh4 as ⟨h5, hh5⟩
        step with sha3_finalize_spec _ _ hh5 as ⟨ex, hex⟩
        step
        rw [fill_u8_bind]
        step
        step
        step with ct_eq_slice_spec as ⟨c, hc⟩
        step with ct_choice.to_bool_spec _ _ hc as ⟨b, hb⟩
        subst hb
        -- The facts the specification needs, each from the posts above.
        have hdl : (nats data.val).length = data.length := by simp [nats]
        have hrl : rest.length = data.length - 16 := by
          simp [Slice.length, o_post2]
        have h4 : s4.length = 32 := by simp [Slice.length, s4_post]
        have h6 : s6.length = 16 := by simp [Slice.length, s6_post]
        have h8 : s8.length = 32 := by simp [Slice.length, s8_post]
        have hm : [] ++ nats s.val ++ nats s1.val ++ nats s2.val ++ nats s3.val ++ nats constant.val =
            OnionDesc.kdfInput (nats self.blinded_key.val) (nats self.subcredential.val)
              self.revision.val (nats salt.val) (nats constant.val) := by
          subst s_post s1_post s2_post s3_post
          simp only [OnionDesc.kdfInput, List.nil_append, Array.val_to_slice]
          rw [be8 a _ a_post]
        rw [hm, h4] at hs5
        rw [hm, h4, h6] at hs7
        rw [hm, h4, h6, h8] at hs9
        simp only [Nat.zero_add, List.drop_zero] at hs5 hs7 hs9
        have hkeys : OnionDesc.keys (nats self.blinded_key.val) (nats self.subcredential.val)
            self.revision.val (nats salt.val) (nats constant.val) = OnionDesc.shake256
              (OnionDesc.kdfInput (nats self.blinded_key.val) (nats self.subcredential.val)
                self.revision.val (nats salt.val) (nats constant.val)) 80 := rfl
        clear hnew hupd hfin hsq hk hk1 hk2 hk3 hk4 hk5 hz hz1 hz2 hz3 hh0 hh1 hh2 hh3 hh4 hh5 hm
        generalize hKdef : OnionDesc.shake256 (OnionDesc.kdfInput (nats self.blinded_key.val)
          (nats self.subcredential.val) self.revision.val (nats salt.val) (nats constant.val)) 80 = K
          at hkeys
        have hKl : K.length = 80 := by rw [← hKdef]; exact shake_length _ _
        rw [shake_take _ 32 80 (by omega), hKdef] at hs5
        rw [shake_take _ (32 + 16) 80 (by omega), hKdef, List.drop_take] at hs7
        rw [hKdef] at hs9
        have hl5 : s5.val.length = 32 := by
          have := congrArg List.length hs5; simp [nats, hKl] at this; exact this
        have hl7 : s7.val.length = 16 := by
          have := congrArg List.length hs7; simp [nats, hKl] at this; exact this
        have hl9 : s9.val.length = 32 := by
          have := congrArg List.length hs9; simp [nats, hKl] at this; omega
        have hkey : nats (to_slice_mut_back s5).val = OnionDesc.secretKey K := by
          rw [to_slice_mut_back_post, Array.from_slice_val _ _ hl5, hs5]; rfl
        have hiv : nats (to_slice_mut_back1 s7).val = OnionDesc.secretIv K := by
          rw [to_slice_mut_back1_post, Array.from_slice_val _ _ hl7, hs7]; rfl
        have hmk : nats (to_slice_mut_back2 s9).val = OnionDesc.macKey K := by
          rw [to_slice_mut_back2_post, Array.from_slice_val _ _ hl9, hs9]
          unfold OnionDesc.macKey
          rw [List.take_of_length_le (by simp [hKl])]
        have hsalt : nats salt.val = (nats data.val).take 16 := by
          rw [o_post1]; simp [nats, List.map_take]
        have hct : nats ct.val = ((nats data.val).drop 16).take (data.length - 48) := by
          rw [r_post1, o_post2, hrl]; simp only [nats, List.map_take, List.map_drop]
          rw [Nat.sub_sub]
        have hmacv : nats mac.val = (nats data.val).drop (data.length - 32) := by
          rw [r_post2, o_post2, hrl]; simp only [nats, List.map_drop, List.drop_drop]
          congr 1; omega
        have hmkl : onion.desc.MAC_KEY_LEN_U64.val = 32 := by
          unfold onion.desc.MAC_KEY_LEN_U64; rfl
        have hsl : onion.desc.SALT_LEN_U64.val = 16 := by
          unfold onion.desc.SALT_LEN_U64; rfl
        have hex' : nats ex.val = OnionDesc.mac (OnionDesc.macKey K) (nats salt.val) (nats ct.val) := by
          simp only [List.nil_append, ← List.map_append] at hex
          rw [nats_sha3 _ _ hex]
          unfold OnionDesc.mac
          simp only [nats_append]
          rw [s10_post, s11_post, s12_post, s13_post]
          simp only [Array.val_to_slice]
          rw [be8 _ _ a1_post, be8 _ _ a2_post, hmkl, hsl, hmk]
        have hspec : OnionDesc.decrypt I.ks (nats self.blinded_key.val) (nats self.subcredential.val)
            self.revision.val (nats constant.val) (nats data.val) =
            if nats ex.val = nats mac.val then
              some (xorFrom (I.ks (OnionDesc.secretKey K) (OnionDesc.secretIv K)) 0 (nats ct.val))
            else none := by
          unfold OnionDesc.decrypt
          rw [if_neg (by omega), hex', hmacv, hct, ← hsalt, ← hkeys, hdl]
        have hiff : s15 = s16 ↔ nats ex.val = nats mac.val := by
          rw [s15_post, s16_post, nats_inj]
          constructor
          · intro e; have := congrArg Slice.val e; simpa [Array.val_to_slice] using this
          · intro e; apply Slice.ext; simpa [Array.val_to_slice] using e
        rw [hspec]
        by_cases hq : s15 = s16
        · rw [if_pos (hiff.mp hq)]
          have hd : decide (s15 = s16) = true := decide_eq_true hq
          rw [hd, if_pos rfl]
          step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 ct (by intros; rfl) as ⟨body, hbody⟩
          have hcn := I.ctr_new
          have hap := I.apply
          step with hcn as ⟨c1, hc1⟩
          simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_eq, bind_ok]
          step with hap _ _ _ hc1 as ⟨_, s18, hr⟩
          show (Bind.bind (core.slice.Slice.fill core.clone.CloneU8
            (to_slice_mut_back s5).to_slice_mut.1 0#u8)
            (fun _ => ok (some ({ slice := s18 } : alloc.vec.Vec Std.U8)))) ⦃ r => _ ⦄
          step with core.slice.Slice.fill.spec core.clone.CloneU8 _ 0#u8
            (by simp [core.clone.CloneU8])
          simp only [Option.map_some, Option.some.injEq]
          show nats s18.val = _
          rw [hr, ← hbody, hkey, hiv]
          rfl
        · rw [if_neg (fun e => hq (hiff.mpr e))]
          have hd : decide (s15 = s16) = false := decide_eq_false hq
          rw [hd]
          simp only [Bool.false_eq_true, if_false, lift, bind_tc_eq, bind_ok, fill_u8_bind]
          show (ok none : Result (Option (alloc.vec.Vec Std.U8))) ⦃ r => _ ⦄
          rw [WP.spec_ok]; rfl
    · have hr : ¬ (32#usize).val ≤ rest.length := by
        simp [Slice.length, o_post2] at h48 ⊢; omega
      step with split_last_chunk_none _ _ hr
      subst r_post
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_eq, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
      unfold OnionDesc.decrypt
      rw [if_pos (by simp [nats, Slice.length] at h48 ⊢; omega)]
      rfl
  · have hr : ¬ (16#usize).val ≤ data.length := by simpa using h16
    simp only [core.slice.Slice.split_first_chunk, dif_neg hr, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    unfold OnionDesc.decrypt
    rw [if_pos (by simp [nats, Slice.length] at h16 ⊢; omega)]
    rfl

/-! ### AES-256-CTR: aes-gcm's cipher

aes-gcm proves `Ctr15::new` and `Ctr::apply` are SP 800-38A counter mode under FIPS 197's AES on
a CPU with the AES instructions (`AesGcm.CtrHost.new256_spec`, `apply_spec`), and its model of
the engine choice reads that as `cpuHasAes`. The layer theorem carries the same hypothesis. -/

theorem toU8_val (x : Std.U8) : (AesGcm.GhashHash.toU8 x).toNat = x.val := rfl

theorem toU8_eq (x : Std.U8) : AesGcm.GhashHash.toU8 x = UInt8.ofNat x.val := by
  apply UInt8.toNat_inj.mp
  rw [toU8_val, UInt8.toNat_ofNat']
  have := x.hBounds
  simp [UScalarTy.numBits] at this
  omega

theorem aesKey_eq (key : Std.Array Std.U8 32#usize) (h : (nats key.val).length = 32) :
    OnionDesc.aesKey (nats key.val) h = AesGcm.CtrHost.key256 key := by
  unfold OnionDesc.aesKey AesGcm.CtrHost.key256
  congr 2
  simp only [nats, List.map_map]
  exact List.map_congr_left (fun x _ => (toU8_eq x).symm)

theorem aesIv_eq (iv : Std.Array Std.U8 16#usize) (h : (nats iv.val).length = 16) :
    OnionDesc.aesIv (nats iv.val) h = AesGcm.GhashHash.blk iv := by
  unfold OnionDesc.aesIv AesGcm.GhashHash.blk
  congr 2
  simp only [nats, List.map_map]
  exact List.map_congr_left (fun x _ => (toU8_eq x).symm)

theorem xorFrom_getElem (key : Nat → Nat) (p : Nat) (l : List Nat) (j : Nat)
    (h : j < (xorFrom key p l).length) (h' : j < l.length) :
    (xorFrom key p l)[j] = l[j] ^^^ key (p + j) := by
  induction l generalizing p j with
  | nil => simp at h'
  | cons x l ih =>
    cases j with
    | zero => simp [xorFrom]
    | succ j =>
      simp only [xorFrom, List.getElem_cons_succ]
      rw [ih (p + 1) j (by simp [OnionDescSpec.xorFrom_length] at h ⊢; omega) (by simp at h'; omega)]
      congr 2; omega

/-- A buffer counter mode wrote, as the specification's stream XOR. -/
theorem nats_of_xorAt (ks : Nat → UInt8) (o : Nat) (d0 d : List Std.U8)
    (hx : AesGcm.CtrMode.XorAt ks o d0 d) :
    nats d = xorFrom (fun p => (ks p).toNat) o (nats d0) := by
  obtain ⟨hl, hj⟩ := hx
  apply List.ext_getElem
  · simp [nats, OnionDescSpec.xorFrom_length, hl]
  · intro j h1 h2
    rw [xorFrom_getElem _ _ _ _ h2 (by simp [nats] at h1 ⊢; omega)]
    have hjd : j < d.length := by simp [nats] at h1; exact h1
    have e := hj j hjd
    rw [getElem!_pos d j hjd, getElem!_pos d0 j (by omega)] at e
    have e2 := congrArg UInt8.toNat e
    rw [UInt8.toNat_xor, toU8_val, toU8_val] at e2
    simp only [nats, List.getElem_map]
    exact e2

/-- The cipher `c` is at the stream `S`: AES-256-CTR under some key and IV, `S.pos` octets in. -/
def AesAt (c : aes_gcm.ctr.Ctr 15#usize) (S : Stream) : Prop :=
  ∃ (k iv : List Nat) (h : k.length = 32 ∧ iv.length = 16),
    AesGcm.CtrHost.CtrState c (Aead.Spec.Gcm.aesCiph Aead.Spec.Aes.aes256 (OnionDesc.aesKey k h.1))
      (OnionDesc.aesIv iv h.2) S.pos ∧ S.key = OnionDesc.aesKs k iv

theorem aes_new (hcpu : aes_gcm.cpuHasAes = true) (k : Std.Array Std.U8 32#usize)
    (iv : Std.Array Std.U8 16#usize) :
    aes_gcm.ctr.Ctr15.new k iv ⦃ c =>
      AesAt c { key := OnionDesc.aesKs (nats k.val) (nats iv.val), pos := 0 } ⦄ := by
  apply WP.spec_mono (AesGcm.CtrHost.new256_spec hcpu k iv)
  intro c hc
  have hk : (nats k.val).length = 32 := by simp [nats]
  have hi : (nats iv.val).length = 16 := by simp [nats]
  refine ⟨nats k.val, nats iv.val, ⟨hk, hi⟩, ?_, rfl⟩
  rw [aesKey_eq k hk, aesIv_eq iv hi]
  exact hc

theorem aes_apply (c : aes_gcm.ctr.Ctr 15#usize) (S : Stream) (s : Slice Std.U8) (hS : AesAt c S) :
    aes_gcm.ctr.Ctr.apply c s ⦃ r => nats r.2.val = (S.apply (nats s.val)).1 ⦄ := by
  obtain ⟨k, iv, h, hst, hkey⟩ := hS
  apply WP.spec_mono (AesGcm.CtrHost.apply_spec c _ _ S.pos hst s)
  intro r hr
  have e : S.key = fun p => (Aead.Spec.Ctr.keystream
      (Aead.Spec.Gcm.aesCiph Aead.Spec.Aes.aes256 (OnionDesc.aesKey k h.1))
      (OnionDesc.aesIv iv h.2) p).toNat := by
    rw [hkey]; funext p; unfold OnionDesc.aesKs; rw [dif_pos h]
  rw [Stream.apply, nats_of_xorAt _ _ _ _ hr.2, e]

/-- aes-gcm's counter mode meets what the layer needs of its cipher. -/
def aesIface (hcpu : aes_gcm.cpuHasAes = true) : DescIface :=
  ⟨OnionDesc.aesKs, AesAt, aes_new hcpu, aes_apply⟩

/-- `Layer::decrypt` is rend-spec-v3's layer decryption (section 2.5.3) with AES-256-CTR, SHAKE-256
and SHA3-256 as the crates compute them: none exactly when the layer is shorter than its salt
and MAC or the MAC differs, and the deciphered octets otherwise. -/
theorem decrypt_aes_spec (hcpu : aes_gcm.cpuHasAes = true) (self : onion.desc.Layer)
    (data constant : Slice Std.U8) :
    onion.desc.Layer.decrypt self data constant ⦃ r =>
      r.map (fun v => nats v.val) = OnionDesc.decrypt OnionDesc.aesKs (nats self.blinded_key.val)
        (nats self.subcredential.val) self.revision.val (nats constant.val) (nats data.val) ⦄ :=
  decrypt_spec (aesIface hcpu) self data constant

/-- Without the CPU's AES instructions, `Ctr15::new` panics: the Armv8 key expansion asserts
`aes::armv8::available`, the opaque `cpuHasAes`, and this build has no other engine. -/
theorem ctr15_new_no_aes (h : aes_gcm.cpuHasAes = false) (key : Std.Array Std.U8 32#usize)
    (iv : Std.Array Std.U8 16#usize) :
    aes_gcm.ctr.Ctr15.new key iv = fail .assertionFailure := by
  have hq : Slice.len (Std.Array.to_slice key) = 32#usize := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val]; simp
  unfold aes_gcm.ctr.Ctr15.new aes_gcm.ctr.Engine.detect aes_gcm.ctr.Engine.armv8
    aes_gcm.ctr.Engine.key_len_is_valid aes_gcm.aes.armv8.expand aes_gcm.aes.armv8.available
  simp [lift, h, massert, AesGcm.CtrHost.r128, AesGcm.CtrHost.r256, hq]

end AnonRpcTor.Proofs.OnionDesc
