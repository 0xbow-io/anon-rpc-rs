/-
`decode_within` (`src/onion/desc.rs`) against rend-spec-v3: a descriptor it accepts for the
blinded key of `identity` in `period` was signed for that key and period (section 2.4), carries
the two layers keyed by them and its revision (section 2.5), and introduction points whose keys
the one descriptor signing key certifies (section 2.5.2.2), with an expiry no earlier than the
clock and no later than any certificate's.
-/
import AnonRpcTor.Proofs.OnionInnerParse
import AnonRpcTor.Proofs.OnionLayers
import AnonRpcTor.Proofs.OnionKeys
import AnonRpcTor.Proofs.OnionMiddle

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionDecode

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionInner AnonRpcTor.Spec.OnionLayers AnonRpcTor.Spec.OnionKeys
open AnonRpcTor.Spec.OnionNetdoc AnonRpcTor.Proofs AnonRpcTor.Proofs.Cert
open AnonRpcTor.Proofs.OnionCertified (bind_ok_inv of_spec)
open AnonRpcTor.Proofs.OnionInnerParse
open AnonRpcTor.Proofs.Lexer (sv)

set_option linter.unusedSimpArgs false

theorem residual_err {T E : Type} (res : core.result.Result Never E) (t : T)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) res = ok (.Ok t)) : False := by
  cases res with
  | Ok v => cases v
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h

theorem from_residual_ok {T E : Type} (res : core.result.Result Never E) (t : T) :
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) res = ok (.Ok t)) = False :=
  eq_false fun h => residual_err res t h

theorem branch_cont_iff {T E : Type} (r : core.result.Result T E) (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v) ↔ r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem ok_or_iff {T E : Type} (o : Option T) (e : E) (x : T) :
    core.option.Option.ok_or o e = ok (.Ok x) ↔ o = some x := by
  cases o <;> simp [core.option.Option.ok_or]

/-- `Outer::parse` ends in `Outer::fields`. -/
theorem parse_fields (text : Str) (o : onion.desc.Outer)
    (h : onion.desc.Outer.parse text = ok (.Ok o)) :
    ∃ sec s, onion.desc.Outer.fields text sec s = ok (.Ok o) := by
  unfold onion.desc.Outer.parse at h
  obtain ⟨a, -, h⟩ := bind_ok_inv h
  obtain ⟨sec0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨r, sec1⟩, -, h⟩ := bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  rcases r with ends | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    rcases ends with _ | ⟨fi, la⟩
    · simp at h
    simp only [Std.uncurry_apply_pair] at h
    repeat' okpeel
    all_goals first
      | exact ⟨_, _, h⟩
      | simp only [from_residual_ok] at h
  · simp [core.result.Result.Insts.CoreOpsTry.branch, from_residual_ok] at h

theorem str_range_le (text : Str) (a b : Nat) : (strRange text a b).val.length ≤ text.val.length := by
  simp only [strRange, Slice.from_val, List.length_take, List.length_drop]; omega

/-- The outer document's expiry is its certificate's, and the certificate is no longer than the
text it was read from. -/
theorem fields_cert (text : Str) (sec : onion.rules.Section 6#usize) (s : Str) (o : onion.desc.Outer)
    (h : onion.desc.Outer.fields text sec s = ok (.Ok o)) :
    (∃ e, Cert.parseEd (nats o.cert.val) = .ok e ∧ o.expires_s.val = Cert.expiresS e) ∧
      o.cert.val.length ≤ text.val.length := by
  unfold onion.desc.Outer.fields at h
  repeat' okpeel
  all_goals try simp only [from_residual_ok] at h
  all_goals simp only [branch_cont_iff] at *
  all_goals subst_vars
  all_goals
    obtain ⟨e, he, hx⟩ := certified_exp _ _ _ ‹onion.inner.certified _ _ = ok (.Ok _)›
    obtain ⟨obj, d, t, -, hd, henc, -⟩ :=
      OnionNetdoc.object_bytes_ok _ _ _ _ ‹onion.rules.Item.object_bytes _ _ onion.desc.CERT_TAG = ok (.Ok _)›
    refine ⟨⟨e, by simpa [alloc.vec.Vec.deref] using he, hx⟩, ?_⟩
    have hl := henc.1
    rw [OnionNetdoc.span_of_eq, ok.injEq] at hd
    have hdl : d.val.length ≤ text.val.length := by
      subst hd; split
      · exact str_range_le _ _ _
      · simp [toStr]
    have hw : (withoutNewlines d).val.length ≤ d.val.length := by
      simp only [withoutNewlines, Slice.from_val]; exact List.length_filter_le _ _
    have hl' : (withoutNewlines d).val.length = 4 * ((_ + 2) / 3) := hl
    omega

theorem from_utf8_ok (s : Slice Std.U8) (t : Str)
    (h : core.str.converts.from_utf8 s = ok (.Ok t)) : t = s := by
  unfold core.str.converts.from_utf8 at h
  split at h
  · simp only [ok.injEq] at h; cases h; rfl
  · simp at h

theorem ne_false {N : Std.Usize} (a b : Std.Array Std.U8 N)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok false) : a = b := by
  unfold core.array.equality.PartialEqArray.ne at h
  rw [OnionNetdoc.array_u8_eq] at h
  simp only [bind_tc_eq, bind_ok, ok.injEq, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at h
  exact Std.Array.ext _ _ h

theorem verify_outer {o : onion.desc.Outer} {v : onion.desc.VerifiedOuter}
    (h : onion.desc.Outer.verify o = ok (some v)) : v.outer = o := by
  unfold onion.desc.Outer.verify at h
  repeat' okpeel
  all_goals try simp only [core.bool.Bool.then_some] at h
  all_goals try split at h
  all_goals try simp only [ok.injEq, Option.some.injEq, reduceCtorEq] at h
  all_goals try subst h
  all_goals rfl

/-- The two layers inside a verified outer document (rend-spec-v3 section 2.5): the first is the
superencrypted blob decrypted and checked under the blinded key, subcredential and revision; the
second is the first layer's `encrypted` object decrypted the same way; and the second parses to
an accepted `Inner`. -/
theorem decrypt_inner_ok (hcpu : aes_gcm.cpuHasAes = true) (vo : onion.desc.VerifiedOuter)
    (sc : Std.Array Std.U8 32#usize) (inner : onion.inner.Inner)
    (h : onion.desc.decrypt_inner vo sc = ok (.Ok inner)) :
    ∃ (m1 : alloc.vec.Vec Std.U8) (s1 : Str) (mid : onion.desc.Middle) (m2 : alloc.vec.Vec Std.U8)
      (s2 : Str),
      middleText OnionDesc.aesKs (nats vo.outer.blinded_key.val) (nats sc.val) vo.outer.revision.val
        (nats vo.outer.superencrypted.val) = some (nats m1.val) ∧
      s1.val = m1.val ∧ onion.desc.Middle.parse s1 = ok (.Ok mid) ∧ OnionNetdoc.MiddleOk s1 mid ∧
      innerText OnionDesc.aesKs (nats vo.outer.blinded_key.val) (nats sc.val) vo.outer.revision.val
        (nats mid.encrypted.val) = some (nats m2.val) ∧
      s2.val = m2.val ∧ onion.inner.Inner.parse s2 = ok (.Ok inner) ∧ InnerOk inner := by
  unfold onion.desc.decrypt_inner at h
  repeat' okpeel
  all_goals try simp only [from_residual_ok] at h
  all_goals simp only [branch_cont_iff, ok_or_iff] at *
  all_goals subst_vars
  rename_i w1 hd1 _ m1 _ s1 hu1 _ mid hmp w2 hd2 _ m2 _ s2 hu2 _ hip ho1 ho2
  rw [ok_or_iff] at ho1 ho2
  subst ho1 ho2
  have e1 := from_utf8_ok _ _ hu1
  have e2 := from_utf8_ok _ _ hu2
  subst e1 e2
  have h1 := of_spec (OnionLayers.verified_decrypt_spec hcpu vo sc) hd1
  have h2 := of_spec (OnionLayers.middle_decrypt_spec hcpu mid vo sc) hd2
  simp only [Option.map_some] at h1 h2
  refine ⟨m1, _, mid, m2, _, h1.symm, by simp [alloc.vec.Vec.deref], hmp,
    OnionNetdoc.middle_parse_ok _ (Lexer.asciiBounded_of_from_utf8 _ _ hu1) _ hmp, h2.symm,
    by simp [alloc.vec.Vec.deref], hip, ?_⟩
  exact parse_ok _ (Lexer.asciiBounded_of_from_utf8 _ _ hu2) _ hip

/-- What a caller of `decode_within` relies on when it accepts descriptor `d` from `text` for
the blinded key `blinded` of `identity` in `period` at time `now_s`:

- the text is UTF-8, at most `len_max` octets, and parses as an outer document `o`
  (`OnionNetdoc.parse_ok` states what that means);
- `o`'s blinded key is `identity` blinded for `period` (rend-spec-v3 section 2.2), and
  `blinded.subcredential` is the subcredential of the two;
- `o`'s descriptor-signing-key certificate is of type 08, names the blinded key as its signer and
  certifies `o.signing_key`, and `outerOk` holds: the signing key's signature on the document and
  the blinded key's on the certificate both verify (section 2.4);
- `d`'s revision is the one the `revision-counter` item states, and its lifetime is `o`'s;
- the first layer is `o`'s superencrypted blob decrypted and checked under the blinded key, the
  subcredential and that revision, and parses as a `Middle` that is `MiddleOk` (section 2.5.1.2:
  auth type `x25519`, the ephemeral key and every `auth-client` in base64, and `encrypted` the
  base64 of the first `encrypted` item's `MESSAGE` object); the second layer is that `encrypted`
  decrypted the same way, and parses as `inner` (section 2.5);
- `inner` names the same signing key, is `InnerOk` (at least one introduction point, each one's
  `auth-key` and `enc-key-cert` certified by that signing key, and an expiry no later than any
  certificate's), and every one of its certificates verifies under the key it names;
- `d`'s introduction points, single-onion flag and SENDME increment are `inner`'s;
- `d` expires at the earlier of the outer certificate's expiry and `inner`'s, and not before
  `now_s`. -/
def Accepted (identity : Std.Array Std.U8 32#usize) (period : onion.keys.TimePeriod)
    (blinded : onion.keys.Blinded) (text : Slice Std.U8) (now_s : Std.U64) (len_max : Std.Usize)
    (d : onion.desc.Descriptor) : Prop :=
  text.length ≤ len_max.val ∧
  ∃ (s : Str) (o : onion.desc.Outer) (ec : Cert.EdCert) (m1 : alloc.vec.Vec Std.U8) (s1 : Str)
    (mid : onion.desc.Middle) (m2 : alloc.vec.Vec Std.U8) (s2 : Str) (inner : onion.inner.Inner),
    s.val = text.val ∧ onion.desc.Outer.parse s = ok (.Ok o) ∧
    blindedKey (nats identity.val) period.interval_num.val period.length_minutes.val =
      some (nats o.blinded_key.val) ∧ o.blinded_key = blinded.key ∧
    nats blinded.subcredential.val = subcredential (nats identity.val) (nats o.blinded_key.val) ∧
    Cert.parseEd (nats o.cert.val) = .ok ec ∧ ec.certType = typeNum .BlindedIdVSigning ∧
    ec.keyType = 1 ∧ ec.signedWith = some (nats o.blinded_key.val) ∧
    ec.certified = nats o.signing_key.val ∧
    OnionDesc.outerOk (nats o.signing_key.val) (nats o.blinded_key.val) (nats o.cert.val)
      (nats o.signed.val) (nats o.signature.val) = true ∧
    d.revision = o.revision ∧ d.lifetime_minutes = o.lifetime_minutes ∧
    (∃ its it w, items (nats (sv s)) = .ok its ∧ outerItem (nats (sv s)) its 3 = some it ∧
      it.arg (nats (sv s)) 0 = some w ∧ parseUnsigned w = some o.revision.val) ∧
    middleText OnionDesc.aesKs (nats o.blinded_key.val) (nats blinded.subcredential.val)
      o.revision.val (nats o.superencrypted.val) = some (nats m1.val) ∧
    s1.val = m1.val ∧ onion.desc.Middle.parse s1 = ok (.Ok mid) ∧ OnionNetdoc.MiddleOk s1 mid ∧
    innerText OnionDesc.aesKs (nats o.blinded_key.val) (nats blinded.subcredential.val)
      o.revision.val (nats mid.encrypted.val) = some (nats m2.val) ∧
    s2.val = m2.val ∧ onion.inner.Inner.parse s2 = ok (.Ok inner) ∧
    inner.signing_key = o.signing_key ∧ InnerOk inner ∧
    (∀ b ∈ inner.certs.val, certVerifies (nats b.val) = true) ∧
    d.intro_points = inner.intro_points ∧ d.single_onion_service = inner.single_onion_service ∧
    d.sendme_inc = inner.sendme_inc ∧
    d.expires_s.val = min (Cert.expiresS ec) inner.expires_s.val ∧ now_s.val ≤ d.expires_s.val

theorem usize_max_lt : Usize.max < 2 ^ 64 := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

theorem nats_length (l : List Std.U8) : (nats l).length = l.length := by simp [nats]

theorem decode_core (hcpu : aes_gcm.cpuHasAes = true) (identity : Std.Array Std.U8 32#usize)
    (period : onion.keys.TimePeriod) (blinded : onion.keys.Blinded)
    (hb : OnionKeys.BlindOk identity period (.Ok blinded)) (text : Slice Std.U8) (now_s : Std.U64)
    (len_max : Std.Usize) (hmax : len_max.val + 99 ≤ Usize.max) (d : onion.desc.Descriptor)
    (s : Str) (o : onion.desc.Outer) (w : Option onion.desc.VerifiedOuter)
    (vo : onion.desc.VerifiedOuter) (inner : onion.inner.Inner) (x : Std.U64)
    (hlen : ¬ Slice.len text > len_max)
    (hs : core.str.converts.from_utf8 text = ok (.Ok s))
    (ho : onion.desc.Outer.parse s = ok (.Ok o))
    (hbk : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 o.blinded_key blinded.key =
      ok false)
    (hv : onion.desc.Outer.verify o = ok w)
    (hw : core.option.Option.ok_or w onion.desc.DescError.OuterValidation = ok (.Ok vo))
    (hi : onion.desc.decrypt_inner vo blinded.subcredential = ok (.Ok inner))
    (hsk : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 inner.signing_key
      o.signing_key = ok false)
    (hcv : onion.inner.Inner.certs_verify inner = ok true)
    (hnow : ¬ now_s > x)
    (hx : lift (core.cmp.impls.OrdU64.min o.expires_s inner.expires_s) = ok x)
    (hy : lift (core.cmp.impls.OrdU64.min o.expires_s inner.expires_s) = ok d.expires_s)
    (hd : d.lifetime_minutes = o.lifetime_minutes ∧ d.revision = o.revision ∧
      d.single_onion_service = inner.single_onion_service ∧ d.sendme_inc = inner.sendme_inc ∧
      d.intro_points = inner.intro_points) :
    Accepted identity period blinded text now_s len_max d := by
  obtain ⟨hdl, hdr, hds, hdi, hdp⟩ := hd
  have hst := from_utf8_ok _ _ hs
  have ha := Lexer.asciiBounded_of_from_utf8 _ _ hs
  obtain ⟨its, f, l, hits, -, -, -, -, -, hsigned, -, -, -, -, ⟨ec, hec, hct, hkt, hsw, hcf⟩,
    ⟨it3, w3, hit3, hw3, hrev⟩, -, -⟩ := OnionNetdoc.parse_ok s ha o ho
  obtain ⟨sec, ss, hfld⟩ := parse_fields s o ho
  obtain ⟨⟨e', he', hexp⟩, hcl⟩ := fields_cert s sec ss o hfld
  rw [hec] at he'
  cases he'
  have hbk' := ne_false _ _ hbk
  have hsk' := ne_false _ _ hsk
  rw [ok_or_iff] at hw
  subst hw
  have hvo := verify_outer hv
  have hlv : text.length ≤ len_max.val := by
    simp only [Slice.len, gt_iff_lt, not_lt] at hlen
    have h2 := (UScalar.le_equiv _ _).mp hlen
    rw [Usize.ofNatCore_val_eq] at h2
    exact h2
  have hsl : s.val.length = text.length := by rw [hst]
  have hsig : o.signed.length ≤ s.val.length := by
    have := congrArg List.length hsigned
    simp only [nats_length, Lexer.sv, slice, List.length_take, List.length_drop] at this
    simp only [Slice.length]; omega
  have hU := usize_max_lt
  have hok := of_spec (OnionOuter.verify_spec o (by omega) (by omega) (by omega)) hv
  simp only [Option.isSome_some] at hok
  obtain ⟨m1, s1, mid, m2, s2, h1, hs1, hmp, hmo, h2, hs2, hip, hio⟩ :=
    decrypt_inner_ok hcpu vo _ inner hi
  rw [hvo] at h1 h2
  have hcvs := of_spec (OnionInner.certs_verify_spec inner) hcv
  simp only [lift, ok.injEq] at hx hy
  obtain ⟨hbl, hsc⟩ := hb
  unfold Accepted
  rw [← hbk'] at hbl hsc
  refine ⟨hlv, s, o, ec, m1, s1, mid, m2, s2, inner, by rw [hst], ho, hbl, hbk', hsc, hec,
    hct, hkt, hsw, hcf, hok.symm, hdr, hdl, ⟨its, it3, w3, hits, hit3, hw3, hrev⟩, h1, hs1, hmp, hmo, h2,
    hs2, hip, Std.Array.ext _ _ (by rw [hsk']), hio, ?_, hdp, hds, hdi, ?_, ?_⟩
  · intro b hb
    exact List.all_eq_true.mp hcvs.symm b hb
  · rw [← hy, core.cmp.impls.OrdU64.min_val, hexp]
  · rw [← hy, hx]
    simp only [gt_iff_lt, not_lt] at hnow
    scalar_tac


/-- `decode_within` accepts a descriptor only as `Accepted` states, for the blinded key and
subcredential `blind` returns for `identity` in `period`. `hcpu` is the AES model's
(`OnionLayers`), and `hmax` keeps the signed text inside the Ed25519 verifier's message bound. -/
theorem decode_within_ok (hcpu : aes_gcm.cpuHasAes = true) (identity : Std.Array Std.U8 32#usize)
    (period : onion.keys.TimePeriod) (blinded : onion.keys.Blinded)
    (hblind : onion.keys.blind identity period = ok (.Ok blinded)) (text : Slice Std.U8) (now_s : Std.U64)
    (cc_sendme_inc : Std.U8) (len_max : Std.Usize) (hmax : len_max.val + 99 ≤ Usize.max)
    (d : onion.desc.Descriptor)
    (h : onion.desc.decode_within text blinded now_s cc_sendme_inc len_max = ok (.Ok d)) :
    Accepted identity period blinded text now_s len_max d := by
  have hb := of_spec (OnionKeys.blind_spec identity period) hblind
  unfold onion.desc.decode_within at h
  repeat' okpeel
  all_goals try simp only [from_residual_ok] at h
  all_goals simp only [branch_cont_iff, Bool.not_eq_true] at *
  all_goals subst_vars
  all_goals
    exact decode_core hcpu identity period blinded hb text now_s len_max hmax _ _ _ _ _ _ _
      ‹_› ‹core.str.converts.from_utf8 text = ok _› ‹onion.desc.Outer.parse _ = ok _›
      ‹core.array.equality.PartialEqArray.ne _ _ blinded.key = ok _› ‹onion.desc.Outer.verify _ = ok _›
      ‹core.option.Option.ok_or _ _ = ok _› ‹onion.desc.decrypt_inner _ _ = ok _›
      ‹core.array.equality.PartialEqArray.ne _ (onion.inner.Inner.signing_key _) _ = ok _›
      ‹onion.inner.Inner.certs_verify _ = ok _› ‹¬ now_s > _› ‹lift _ = ok _› ‹lift _ = ok _›
      ⟨rfl, rfl, rfl, by simp_all, rfl⟩

/-- `hmax` holds of the default bound `decode` passes. -/
example : onion.desc.DESC_LEN_MAX_DEFAULT.val + 99 ≤ Usize.max := by
  unfold onion.desc.DESC_LEN_MAX_DEFAULT
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

end AnonRpcTor.Proofs.OnionDecode
