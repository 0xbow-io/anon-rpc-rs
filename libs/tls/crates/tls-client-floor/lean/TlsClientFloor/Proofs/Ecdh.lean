import TlsClientFloor.Proofs.Octets
import TlsClientFloor.Proofs.P384Key
import EccP256.Proofs.SecretKey
import X25519.Proofs.X25519Group
import Sha2Hmac.Proofs.Hw256

/-!
# Ephemeral ECDH

Key generation and agreement on X25519, P-256 and P-384 compute the specification's `ecdhePublic`
and `ecdheShared` for the private key drawn, by ecc-25519's, ecc-p256's and ecc-p384's theorems.
The entropy source is assumed to leave the buffer's length alone, which every Rust `fill` does.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor

namespace TlsClientFloor

open TlsClient TlsClient.CodecP TlsClient.MessageP TlsClient.SessionP TlsClient.AgreeP

/-- The entropy source returns, and fills the buffer it is given. -/
def Fill {E : Type} (e : Entropy E) (x : E) : Prop :=
  ∀ s : Slice Std.U8, e.fill x s ⦃ r => r.2.length = s.length ⦄

theorem draw_spec {E : Type} {e : Entropy E} {x : E} (h : Fill e x) (s : Slice Std.U8) :
    draw e x s ⦃ r => r.2.length = s.length ∧ (r.1 = .Ok () ∨ r.1 = .Err ()) ⦄ := by
  unfold draw
  apply WP.spec_bind (h s)
  rintro ⟨b, s1⟩ h1
  cases b <;> simpa using h1

theorem wipe_ok {N : Std.Usize} (a : Array Std.U8 N) :
    tls_client_floor.Array.Insts.Ct_wipeWipeWipe.wipe (tls_client_floor.ct_wipe.wipe.Wipe.Blanket
      tls_client_floor.U8.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  have : ∀ l : List Std.U8, l.mapM (fun _ => (ok 0#u8 : Result Std.U8)) =
      ok (List.replicate l.length 0#u8) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.mapM_cons, ih]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair]
      rfl
  unfold tls_client_floor.Array.Insts.Ct_wipeWipeWipe.wipe
  have hw : (tls_client_floor.ct_wipe.wipe.Wipe.Blanket
    tls_client_floor.U8.Insts.Ct_wipeWipePlain).wipe =
      fun _ => (ok 0#u8 : Result Std.U8) := rfl
  rw [hw, this, bind_ok, dif_pos (by simp), WP.spec_ok]
  trivial

/-- `put` copies `value` to the front of `out`, or refuses a shorter `out`. -/
theorem kex_put_spec (value out : Slice Std.U8) :
    kex.put value out ⦃ r => r.2.length = out.length ∧ match r.1 with
      | .Ok n => n.val = value.length ∧ (out.length = value.length → r.2.val = value.val)
      | .Err _ => out.length < value.length ⦄ := by
  unfold kex.put core.slice.Slice.get_mut
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
  by_cases h : value.length ≤ out.length
  · rw [if_pos (by scalar_tac)]
    simp only [bind_tc_ok, bind_ok, uncurry_apply_pair]
    step with core.slice.Slice.copy_from_slice.step_spec as ⟨v, hv⟩
    subst hv
    rw [dif_pos (by scalar_tac)]
    refine ⟨by simp [Slice.length], by scalar_tac, fun he => ?_⟩
    have := front_take (l := out.val) (s := v.val) (n := v.val.length) rfl h
    simp only [Slice.from_val]
    have hl : (out.val.setSlice! 0 v.val).length = v.val.length := by
      simpa [Slice.length] using he
    rw [← hl, List.take_length] at this
    exact this
  · rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨trivial, by omega⟩

/-- The X25519 check's compare is tls-client's `ct_equal`. -/
theorem floor_ct_equal_spec (a b : Slice Std.U8) :
    tls_client_floor.tls_client.schedule.ct_equal a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold tls_client_floor.tls_client.schedule.ct_equal
  exact TlsClient.ScheduleP.ct_equal_spec a b

/-! ## Agreement -/

abbrev ecdhInst {E : Type} (e : Entropy E) := (floor e).EcdhSecretInst

theorem try_from_ok (N : Std.Usize) (s : Slice Std.U8) (h : s.length = N.val) :
    ∃ a : Array Std.U8 N, core.array.TryFromSharedArraySlice.try_from N s = ok (.Ok a) ∧
      a.val = s.val := by
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dif_pos (by scalar_tac)]
  exact ⟨_, rfl, by simp⟩

theorem try_from_err (N : Std.Usize) (s : Slice Std.U8) (h : s.length ≠ N.val) :
    ∃ e, core.array.TryFromSharedArraySlice.try_from N s = ok (.Err e) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dif_neg (by scalar_tac)]
  exact ⟨_, rfl⟩

theorem x25519_rep {E : Type} (e : Entropy E) (k : Array Std.U8 32#usize) :
    EcdhRep (ecdhInst e) .X25519 (bs k.val) (.X25519 k) where
  agrees peer out hp _ ho := by
    change kex.EcdhKey.Insts.Tls_clientProviderEcdhSecret.agree (.X25519 k) peer out ⦃ _ ⦄
    unfold kex.EcdhKey.Insts.Tls_clientProviderEcdhSecret.agree
    simp only [shareLen, secretLen] at hp ho
    obtain ⟨a, ha, hav⟩ := try_from_ok 32#usize peer (by simpa using hp)
    simp only [ha, bind_tc_ok, bind_ok, uncurry_apply_pair, map_err_ok, branch_ok]
    step with _root_.x25519.x25519_spec k a as ⟨z, hz⟩
    have hzs : bs z.val = Tls.Spec.ofList
        (Ecc.Spec.X25519.x25519 (bs k.val).toList (bs peer.val).toList) := by
      rw [bs_toList, bs_toList, ← hav]
      exact congrArg Tls.Spec.ofList hz
    have hsh := x25519_shared (bs k.val) (bs peer.val) _ (by simpa [Slice.length] using hp) hzs
    step as ⟨s, hs⟩
    step as ⟨s0, hs0⟩
    step with floor_ct_equal_spec s s0 as ⟨r, hr⟩
    have hsz : s.val = z.val := by rw [hs]; simp
    have hs0z : s0.val = List.replicate 32 0#u8 := by rw [hs0]; simp [Array.repeat]
    have hzl : z.val.length = 32 := by simp
    rw [allZero_bs z.val 32 hzl] at hsh
    rw [hsz, hs0z] at hr
    cases r
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨s1, hs1⟩
      have hs1z : s1.val = z.val := by rw [hs1]; simp
      step with kex_put_spec s1 out as ⟨r1, hl, hn⟩
      obtain ⟨n, out1⟩ := r1
      simp only [bind_ok, uncurry_apply_pair]
      step with wipe_ok
      refine ⟨hl, ?_⟩
      cases n with
      | Ok n =>
        obtain ⟨h1, h2⟩ := hn
        refine ⟨by rw [h1, Slice.length, hs1z, hzl]; rfl, ?_⟩
        simp only [isX, if_true]
        rw [h2 (by rw [ho, Slice.length, hs1z, hzl]), hs1z]
        exact hzs
      | Err x => exact absurd hn (by rw [ho, Slice.length, hs1z, hzl]; omega)
    · rw [if_pos rfl]
      simp only [bind_ok, uncurry_apply_pair]
      step with wipe_ok
      rw [if_pos (by simpa using hr.symm)] at hsh
      exact hsh

theorem toBytes_bs (s : Slice Std.U8) : _root_.ecc_field.toBytes s = (bs s.val).toList := by
  rw [bs_toList]; exact map_ofNat s.val

/-- The specification's share checks on a `65`- or `97`-octet share that starts with `04`. -/
theorem decodeEcPoint_eq (C : Ecc.Spec.Curve) (b : ByteArray) (h : b.size = 2 * C.fieldLen + 1)
    (h4 : b[0]! = 4) : Tls.Spec.decodeEcPoint C b =
      (C.decodePoint? b.toList).bind fun P => C.partialPublicKeyValidation P.toCandidate := by
  unfold Tls.Spec.decodeEcPoint
  rw [ite_of_neg (by rintro (h' | h'); exacts [h' h, h' h4])]
  rfl

theorem ecdheShared_curve (C : Ecc.Spec.Curve) (d b : ByteArray) :
    Tls.Spec.ecdheShared (.curve C) d b = match Tls.Spec.decodeEcPoint C b with
      | none => .error .illegalParameter
      | some Q => match C.cdh? (Tls.Spec.bytesToNat d) Q with
        | none => .error .illegalParameter
        | some z => .ok (Tls.Spec.ofList z) := by
  unfold Tls.Spec.ecdheShared
  cases h1 : Tls.Spec.decodeEcPoint C b with
  | none => simp only [h1]; rfl
  | some Q =>
    simp only [h1]
    cases h2 : C.cdh? (Tls.Spec.bytesToNat d) Q <;> simp only [h2] <;> rfl

theorem head_four (s : Slice Std.U8) (h : 0 < s.length) (h4 : s.val[0]! = 4#u8) :
    (bs s.val)[0]! = 4 := by
  rw [bs_head s.val h]
  have : s.val[0] = 4#u8 := by rw [← h4, getElem!_pos]
  rw [this]; rfl

/-- The public value's array as an octet string, from the crates' form of it. -/
theorem octs_bs {N : Std.Usize} (a : Array Std.U8 N) (l : List UInt8)
    (h : a.val.map (fun b => UInt8.ofNat b.val) = l) : bs a.val = Tls.Spec.ofList l := by
  rw [← h, map_ofNat]; rfl

theorem p256_rep {E : Type} (e : Entropy E) (k : _root_.ecc_p256.keys.SecretKey)
    (d : Ecc.Spec.P256.Fn) (hk : ecc_p256.KeyOf k d) (b : ByteArray)
    (hb : Tls.Spec.bytesToNat b = d.val) :
    EcdhRep (ecdhInst e) .P256 b (.P256 k) where
  agrees peer out hp h4 ho := by
    change kex.EcdhKey.Insts.Tls_clientProviderEcdhSecret.agree (.P256 k) peer out ⦃ _ ⦄
    unfold kex.EcdhKey.Insts.Tls_clientProviderEcdhSecret.agree
    simp only [shareLen, secretLen, isX, specEcdh, Bool.false_eq_true, if_false, forall_const] at *
    simp only [kex.P256_SHARE, kex.UNCOMPRESSED]
    have hlen : Slice.len peer = 65#usize := by scalar_tac
    simp only [hlen, bne_self_eq_false, Bool.false_eq_true, if_false]
    step as ⟨i, hi⟩
    have hi4 : i = 4#u8 := by rw [hi, ← h4, getElem!_pos]
    subst hi4
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    have hdec := decodeEcPoint_eq Ecc.Spec.P256.curve (bs peer.val)
      (by rw [show Ecc.Spec.P256.curve.fieldLen = 32 from ecc_p256.byteLen_p]
          simpa [Slice.length] using hp)
      (head_four peer (by omega) h4)
    rw [ecdheShared_curve, hdec, hb]
    step with ecc_p256.public_key_from_sec1_spec peer as ⟨r, hr⟩
    rw [toBytes_bs] at hr
    have hon : ∀ Q, ((Ecc.Spec.P256.curve.decodePoint? (bs peer.val).toList).bind fun P =>
        Ecc.Spec.P256.curve.partialPublicKeyValidation P.toCandidate) = some Q →
        EccP256.Curve.OnC Q := by
      intro Q h
      obtain ⟨P, -, hv⟩ := Option.bind_eq_some_iff.mp h
      exact ecc_p256.onCurve_of_partial hv
    generalize ((Ecc.Spec.P256.curve.decodePoint? (bs peer.val).toList).bind fun P =>
      Ecc.Spec.P256.curve.partialPublicKeyValidation P.toCandidate) = o at hr hdec hon ⊢
    cases o with
    | none =>
      obtain ⟨x, rfl⟩ := hr
      simp only [map_err_err, bind_tc_ok, bind_ok, uncurry_apply_pair, branch_err, residual_err,
        WP.spec_ok,
        kex.EcdhSecretEcdhKey.agree.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorProviderError.call_once]
      trivial
    | some Q =>
      obtain ⟨pk, rfl, hpk⟩ := hr
      have hon := hon Q rfl
      simp only [map_err_ok, bind_tc_ok, bind_ok, uncurry_apply_pair, branch_ok]
      step with ecc_p256.diffie_hellman_spec k d hk pk Q hpk hon as ⟨r, ss, hr, hz⟩
      subst hr
      simp only [map_err_ok, bind_tc_ok, bind_ok, uncurry_apply_pair, branch_ok, hz,
        _root_.ecc_p256.keys.SharedSecret.as_bytes]
      step as ⟨s, hs⟩
      have hsl : s.length = 32 := by rw [Slice.length, hs]; simp
      apply WP.spec_mono (kex_put_spec s out)
      rintro ⟨n, out1⟩ ⟨hl, hn⟩
      refine ⟨hl, ?_⟩
      cases n with
      | Ok n =>
        refine ⟨by rw [hn.1, hsl], ?_⟩
        rw [hn.2 (by omega), hs, Array.val_to_slice]
        exact congrArg _ (octs_bs ss.bytes _ rfl).symm
      | Err x => exact absurd hn (by omega)

theorem p384_rep {E : Type} (e : Entropy E) (k : _root_.ecc_p384.ecdh.SecretKey)
    (d : Ecc.Spec.P384.Fn) (hk : ecc_p384.ReprS k.scalar d) (b : ByteArray)
    (hb : Tls.Spec.bytesToNat b = d.val) :
    EcdhRep (ecdhInst e) .P384 b (.P384 k) where
  agrees peer out hp h4 ho := by
    change kex.EcdhKey.Insts.Tls_clientProviderEcdhSecret.agree (.P384 k) peer out ⦃ _ ⦄
    unfold kex.EcdhKey.Insts.Tls_clientProviderEcdhSecret.agree
    simp only [shareLen, secretLen, isX, specEcdh, Bool.false_eq_true, if_false, forall_const] at *
    simp only [kex.P384_SHARE, kex.UNCOMPRESSED]
    have hlen : Slice.len peer = 97#usize := by scalar_tac
    simp only [hlen, bne_self_eq_false, Bool.false_eq_true, if_false]
    step as ⟨i, hi⟩
    have hi4 : i = 4#u8 := by rw [hi, ← h4, getElem!_pos]
    subst hi4
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    have hdec := decodeEcPoint_eq Ecc.Spec.P384.curve (bs peer.val)
      (by rw [show Ecc.Spec.P384.curve.fieldLen = 48 from ecc_p384.byteLen_p]
          simpa [Slice.length] using hp)
      (head_four peer (by omega) h4)
    rw [ecdheShared_curve, hdec, hb]
    step with ecc_p384.public_key_from_sec1_spec peer as ⟨r, hr⟩
    rw [toBytes_bs] at hr
    have hon : ∀ Q, ((Ecc.Spec.P384.curve.decodePoint? (bs peer.val).toList).bind fun P =>
        Ecc.Spec.P384.curve.partialPublicKeyValidation P.toCandidate) = some Q →
        EccP384.Curve.OnC Q := by
      intro Q h
      obtain ⟨P, -, hv⟩ := Option.bind_eq_some_iff.mp h
      exact ecc_p384.onCurve_of_partial hv
    generalize ((Ecc.Spec.P384.curve.decodePoint? (bs peer.val).toList).bind fun P =>
      Ecc.Spec.P384.curve.partialPublicKeyValidation P.toCandidate) = o at hr hdec hon ⊢
    cases o with
    | none =>
      obtain ⟨x, rfl⟩ := hr
      simp only [map_err_err, bind_tc_ok, bind_ok, uncurry_apply_pair, branch_err, residual_err,
        WP.spec_ok,
        kex.EcdhSecretEcdhKey.agree.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorProviderError.call_once]
      trivial
    | some Q =>
      obtain ⟨pk, rfl, hpk⟩ := hr
      have hon := hon Q rfl
      simp only [map_err_ok, bind_tc_ok, bind_ok, uncurry_apply_pair, branch_ok]
      cases Q with
      | infinity => exact absurd hpk (by simp [ecc_p384.AffRepr])
      | affine x y =>
      step with ecc_p384.diffie_hellman_spec k pk d hk x y hpk.1 hpk.2 hon as ⟨r, hr⟩
      cases hz : Ecc.Spec.P384.curve.cdh? d.val (.affine x y) with
      | none =>
        rw [hz] at hr
        subst hr
        simp only [map_err_err, bind_tc_ok, bind_ok, uncurry_apply_pair, branch_err, residual_err,
          WP.spec_ok,
          kex.EcdhSecretEcdhKey.agree.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorProviderError.call_once]
        trivial
      | some z =>
      rw [hz] at hr
      obtain ⟨ss, rfl, hss⟩ := hr
      simp only [map_err_ok, bind_tc_ok, bind_ok, uncurry_apply_pair, branch_ok,
        _root_.ecc_p384.ecdh.SharedSecret.as_bytes]
      step as ⟨s, hs⟩
      have hsl : s.length = 48 := by rw [Slice.length, hs]; simp
      apply WP.spec_mono (kex_put_spec s out)
      rintro ⟨n, out1⟩ ⟨hl, hn⟩
      refine ⟨hl, ?_⟩
      cases n with
      | Ok n =>
        refine ⟨by rw [hn.1, hsl], ?_⟩
        rw [hn.2 (by omega), hs, Array.val_to_slice]
        exact congrArg _ (octs_bs ss.bytes _ hss).symm
      | Err x => exact absurd hn (by omega)


/-! ## Key generation -/

/-- A parsed scalar is one that `parse` accepts from some string of `N` octets. -/
theorem scalar_spec {K E : Type} {N : Std.Usize} (S : kex.Scalar K N) (Q : K → Prop)
    (hS : ∀ b, S.parse b ⦃ o => ∀ k, o = some k → Q k ⦄) {e : Entropy E} {x : E} (h : Fill e x) :
    kex.scalar S e x ⦃ r => ∀ k, r = .Ok k → Q k ⦄ := by
  unfold kex.scalar kex.scalar_loop
  apply loop.spec_decr_nat (fun (y : Array Std.U8 N × Std.Usize) => 4 - y.2.val)
    (fun y => y.2.val ≤ 4)
  · rintro ⟨b, draws⟩ hd
    simp only at hd ⊢
    unfold kex.scalar_loop.body
    simp only [kex.MAX_SCALAR_DRAWS]
    split
    · step with wipe_ok
      simp [core.option.Option.ok_or]
    · rename_i hne
      have : draws.val ≠ 4 := fun h => hne (UScalar.eq_of_val_eq h)
      step as ⟨d1, hd1⟩
      step as ⟨s, back, hs, hback⟩
      step with draw_spec h s as ⟨r, s1, h1, h2⟩
      rcases h2 with rfl | rfl
      · simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
        step with hS (back s1) as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok]; omega
        | some k =>
          step with wipe_ok
          simp only [core.option.Option.ok_or, bind_tc_ok, bind_ok, uncurry_apply_pair, WP.spec_ok]
          intro k' hk'; cases hk'; exact ho k rfl
      · simp only [branch_err, residual_err, bind_tc_ok, bind_ok, uncurry_apply_pair, WP.spec_ok]
        intro k hk; cases hk
  · simp

theorem octs_map {N : Std.Usize} (a : Array Std.U8 N) :
    (bs a.val).toList = a.val.map fun b => UInt8.ofNat b.val := by
  rw [bs_toList, map_ofNat]

/-- P-256's parsed key stands for the integer its octets spell, which is in `[1, n − 1]`. -/
theorem parse_p256 (b : Array Std.U8 32#usize) :
    _root_.tls_client_floor.ecc_p256.keys.SecretKey.Insts.Tls_client_floorKexScalar32.parse b
      ⦃ o => ∀ k, o = some k → ∃ d, ecc_p256.KeyOf k d ∧
        ∃ b : ByteArray, Tls.Spec.bytesToNat b = d.val ⦄ := by
  change (do let r ← _root_.ecc_p256.keys.SecretKey.from_bytes b
             tls_client_floor.core.result.Result.ok r) ⦃ _ ⦄
  step with ecc_p256.secret_key_from_bytes_spec b as ⟨r, hr⟩
  obtain ⟨hr1, hr2⟩ := hr
  by_cases h : Ecc.Spec.octetsToInteger (ecc_p256.octs b) ≠ 0 ∧
      Ecc.Spec.octetsToInteger (ecc_p256.octs b) < Ecc.Spec.P256.n
  · obtain ⟨key, d, rfl, hk, hd⟩ := hr1 h
    simp only [tls_client_floor.core.result.Result.ok, WP.spec_ok]
    intro k hk'; cases hk'
    refine ⟨d, hk, bs b.val, ?_⟩
    rw [bytesToNat_eq, octs_map b, hd]; rfl
  · rw [hr2 h]
    simp [tls_client_floor.core.result.Result.ok]

theorem parse_p384 (b : Array Std.U8 48#usize) :
    _root_.tls_client_floor.ecc_p384.ecdh.SecretKey.Insts.Tls_client_floorKexScalar48.parse b
      ⦃ o => ∀ k, o = some k → ∃ d, d ≠ 0 ∧ ecc_p384.ReprS k.scalar d ∧
        ∃ b : ByteArray, Tls.Spec.bytesToNat b = d.val ⦄ := by
  change (do let r ← _root_.ecc_p384.ecdh.SecretKey.from_bytes b
             tls_client_floor.core.result.Result.ok r) ⦃ _ ⦄
  step with TlsClientFloor.P384KeyP.secret_key_from_bytes_spec b as ⟨r, hr⟩
  cases r with
  | Err x => simp [tls_client_floor.core.result.Result.ok]
  | Ok key =>
    simp only [tls_client_floor.core.result.Result.ok, WP.spec_ok]
    intro k hk'; cases hk'
    obtain ⟨d, h0, hk, hd⟩ := hr _ rfl
    refine ⟨d, h0, hk, bs b.val, ?_⟩
    rw [bytesToNat_eq, octs_map b, hd]; rfl

theorem public_curve (C : Ecc.Spec.Curve) (b : ByteArray) (n : Nat)
    (h : Tls.Spec.bytesToNat b = n) (h0 : n ≠ 0) (hn : n < C.n) :
    Tls.Spec.ecdhePublic (.curve C) b =
      some (Tls.Spec.ofList (C.encodePoint false (C.smul n C.g))) := by
  unfold Tls.Spec.ecdhePublic
  simp only [h]
  rw [if_pos ⟨by omega, hn⟩]; rfl

/-- `public` writes the public value of a key that stands for the private octets `d`. -/
def PublicOk (k : kex.EcdhKey) (n : Nat) (v : Option ByteArray) : Prop :=
  ∀ out : Slice Std.U8, kex.EcdhKey.public k out ⦃ r => r.2.length = out.length ∧ match r.1 with
    | .Ok i => i.val = n ∧ (out.length = n → v = some (bs r.2.val))
    | .Err _ => True ⦄

theorem public_of_put {N : Std.Usize} (a : Array Std.U8 N) (out : Slice Std.U8) (v : ByteArray)
    (hv : bs a.val = v) :
    (do let s ← lift (Array.to_slice a); kex.put s out) ⦃ r => r.2.length = out.length ∧
      match r.1 with
        | .Ok i => i.val = N.val ∧ (out.length = N.val → some v = some (bs r.2.val))
        | .Err _ => True ⦄ := by
  step as ⟨s, hs⟩
  have hsl : s.length = N.val := by rw [Slice.length, hs]; simp
  apply WP.spec_mono (kex_put_spec s out)
  rintro ⟨n, o⟩ ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  cases n with
  | Ok i =>
    refine ⟨by rw [h2.1, hsl], fun h => ?_⟩
    rw [h2.2 (by omega), hs, Array.val_to_slice, hv]
  | Err x => trivial

theorem public_x25519 (k : Array Std.U8 32#usize) :
    PublicOk (.X25519 k) 32 (Tls.Spec.ecdhePublic .x25519 (bs k.val)) := by
  intro out
  unfold kex.EcdhKey.public
  step with _root_.x25519.x25519_base_rfc_spec k as ⟨a, ha⟩
  refine public_of_put a out _ ?_
  rw [bs_toList]
  exact congrArg Tls.Spec.ofList ha

theorem public_p256 (k : _root_.ecc_p256.keys.SecretKey) (d : Ecc.Spec.P256.Fn)
    (hk : ecc_p256.KeyOf k d) (b : ByteArray) (hb : Tls.Spec.bytesToNat b = d.val) :
    PublicOk (.P256 k) 65 (Tls.Spec.ecdhePublic (.curve Ecc.Spec.P256.curve) b) := by
  intro out
  rw [public_curve _ b _ hb (ecc_p256.val_ne_zero.mp hk.ne_zero) d.isLt]
  have hp := hk.public
  cases hS : Ecc.Spec.P256.curve.smul d.val Ecc.Spec.P256.curve.g with
  | infinity => rw [hS] at hp; exact absurd hp (by simp [ecc_p256.AffRepr])
  | affine x y =>
    rw [hS] at hp
    unfold kex.EcdhKey.public _root_.ecc_p256.keys.SecretKey.public_key
      tls_client_floor.ecc_p256.keys.PublicKey.point
      _root_.ecc_p256.keys.PublicKey.impl.point
    simp only [bind_tc_ok, bind_ok, uncurry_apply_pair]
    step with ecc_p256.to_uncompressed_spec k.public.point x y hp.1 hp.2 as ⟨a, ha⟩
    exact public_of_put a out _ (octs_bs a _ ha)

theorem public_p384 (k : _root_.ecc_p384.ecdh.SecretKey) (d : Ecc.Spec.P384.Fn)
    (hk : ecc_p384.ReprS k.scalar d) (h0 : d ≠ 0) (b : ByteArray)
    (hb : Tls.Spec.bytesToNat b = d.val) :
    PublicOk (.P384 k) 97 (Tls.Spec.ecdhePublic (.curve Ecc.Spec.P384.curve) b) := by
  intro out
  rw [public_curve _ b _ hb (ecc_p384.val_ne_zero.mp h0) d.isLt]
  unfold kex.EcdhKey.public tls_client_floor.ecc_p384.ecdh.PublicKey.point
    _root_.ecc_p384.ecdh.PublicKey.impl.point
  step with TlsClientFloor.P384KeyP.public_key_spec k d hk h0 as ⟨pk, hp⟩
  cases hS : Ecc.Spec.P384.curve.smul d.val Ecc.Spec.P384.curve.g with
  | infinity => rw [hS] at hp; exact absurd hp (by simp [ecc_p384.AffRepr])
  | affine x y =>
    rw [hS] at hp
    step with ecc_p384.to_uncompressed_spec pk.point x y hp.1 hp.2 as ⟨a, ha⟩
    exact public_of_put a out _ (octs_bs a _ ha)

/-- What `generate` does with a key once it has one: write its public value and check the length. -/
theorem finish_spec (k : kex.EcdhKey) (n : Nat) (v : Option ByteArray) (h : PublicOk k n v)
    (out : Slice Std.U8) (ho : out.length = n) (Q : kex.EcdhKey → ByteArray → Prop)
    (hQ : ∀ b, v = some b → Q k b)
    (f : core.result.Result Std.Usize Unit × Slice Std.U8 →
      Result (core.result.Result kex.EcdhKey Unit × Slice Std.U8))
    (hok : ∀ i o, o.length = n → i.val = n → f (.Ok i, o) = ok (.Ok k, o))
    (herr : ∀ x o, ∃ y, f (.Err x, o) = ok (.Err y, o)) :
    (kex.EcdhKey.public k out >>= f) ⦃ x => x.2.length = out.length ∧ match x.1 with
      | .Ok k => Q k (bs x.2.val)
      | .Err _ => True ⦄ := by
  apply WP.spec_bind (h out)
  rintro ⟨r, o⟩ ⟨h1, h2⟩
  have h1 : o.length = out.length := h1
  cases r with
  | Ok i =>
    rw [hok i o (by omega) h2.1, WP.spec_ok]
    exact ⟨h1, hQ _ (h2.2 ho)⟩
  | Err x =>
    obtain ⟨y, hy⟩ := herr x o
    rw [hy, WP.spec_ok]
    exact ⟨h1, trivial⟩

theorem ecdh_law {E : Type} (e : Entropy E) (p : Floor E) (hf : Fill e p.entropy) (g)
    (out : Slice Std.U8) (ho : out.length = shareLen g) :
    (floor e).ecdh_generate p g out ⦃ x => x.2.length = out.length ∧ match x.1 with
      | .Ok k => ∃ d, EcdhRep (ecdhInst e) g d k ∧
          Tls.Spec.ecdhePublic (specEcdh g) d = some (bs x.2.val)
      | .Err _ => True ⦄ := by
  change kex.EcdhKey.generate e g p.entropy out ⦃ _ ⦄
  unfold kex.EcdhKey.generate
  cases g <;> simp only [specEcdh, shareLen] at ho ⊢
  · step as ⟨s, back, hs, hback⟩
    step with draw_spec hf s as ⟨r, s1, h1, h2⟩
    rcases h2 with rfl | rfl
    · simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
      refine finish_spec (.X25519 (back s1)) 32 _ (public_x25519 _) out ho
        (fun k b => ∃ d, EcdhRep (ecdhInst e) .X25519 d k ∧ Tls.Spec.ecdhePublic .x25519 d = some b)
        (fun b hb => ⟨_, x25519_rep e _, hb⟩) _ ?_ ?_
      · intro i o h1 h2
        have : i = Slice.len o := by scalar_tac
        subst this
        simp [branch_ok]
      · intro x o; exact ⟨(), by
          simp only [uncurry_apply_pair, branch_err, bind_tc_ok, bind_ok, residual_err]⟩
    · simp only [branch_err, residual_err, bind_tc_ok, bind_ok, uncurry_apply_pair, WP.spec_ok]
      exact ⟨trivial, trivial⟩
  · step with scalar_spec
      tls_client_floor.ecc_p256.keys.SecretKey.Insts.Tls_client_floorKexScalar32 _ parse_p256 hf as
        ⟨r, hr⟩
    cases r with
    | Err x =>
      simp only [branch_err, residual_err, bind_tc_ok, bind_ok, uncurry_apply_pair, WP.spec_ok]
      exact ⟨trivial, trivial⟩
    | Ok k =>
      obtain ⟨d, hk, b, hb⟩ := hr k rfl
      simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
      refine finish_spec (.P256 k) 65 _ (public_p256 k d hk b hb) out ho
        (fun k b => ∃ d, EcdhRep (ecdhInst e) .P256 d k ∧
          Tls.Spec.ecdhePublic (.curve Ecc.Spec.P256.curve) d = some b)
        (fun _ h => ⟨b, p256_rep e k d hk b hb, h⟩) _ ?_ ?_
      · intro i o h1 h2
        have : i = Slice.len o := by scalar_tac
        subst this
        simp [branch_ok]
      · intro x o; exact ⟨(), by
          simp only [uncurry_apply_pair, branch_err, bind_tc_ok, bind_ok, residual_err]⟩
  · step with scalar_spec
      tls_client_floor.ecc_p384.ecdh.SecretKey.Insts.Tls_client_floorKexScalar48 _ parse_p384 hf as
        ⟨r, hr⟩
    cases r with
    | Err x =>
      simp only [branch_err, residual_err, bind_tc_ok, bind_ok, uncurry_apply_pair, WP.spec_ok]
      exact ⟨trivial, trivial⟩
    | Ok k =>
      obtain ⟨d, h0, hk, b, hb⟩ := hr k rfl
      simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
      refine finish_spec (.P384 k) 97 _ (public_p384 k d hk h0 b hb) out ho
        (fun k b => ∃ d, EcdhRep (ecdhInst e) .P384 d k ∧
          Tls.Spec.ecdhePublic (.curve Ecc.Spec.P384.curve) d = some b)
        (fun _ h => ⟨b, p384_rep e k d hk b hb, h⟩) _ ?_ ?_
      · intro i o h1 h2
        have : i = Slice.len o := by scalar_tac
        subst this
        simp [branch_ok]
      · intro x o; exact ⟨(), by
          simp only [uncurry_apply_pair, branch_err, bind_tc_ok, bind_ok, residual_err]⟩

end TlsClientFloor
