import TlsClient.Proofs.Cert12
import TlsClient.Proofs.Steps
import TlsClient.Proofs.Shares
import Tls.Spec.KeyExchange12

/-!
# The TLS 1.2 ServerKeyExchange and the agreement

`handshake::server_key_exchange` against `Tls.Spec.Tls12.checkServerKeyExchange` and
`Tls.Spec.Tls12.agree12`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Ske12P

open TlsClient.CodecP TlsClient.MessageP TlsClient.RecordP TlsClient.Hello12P
open Tls.Spec (Decoder DecodeError Cursor)
open Tls.Spec.Tls12 (Reader decodeServerKeyExchangeBody)

/-- The Rust ServerKeyExchange against the specification's. -/
def SkeRel (x : tls12.messages.ServerKeyExchange) (s : Tls.Spec.Tls12.ServerKeyExchange) : Prop :=
  bs x.params.val = s.params ∧ x.params.length ≤ 259 ∧ x.group.val = s.group ∧
    bs x.point.val = s.point ∧ x.scheme.val = s.scheme ∧ bs x.signature.val = s.signature ∧
    x.signature.length < 2 ^ 16

theorem fail_bind {α β : Type} (a : Tls.Spec.AlertDescription) (k : α → Reader β) (c : Cursor) :
    StateT.run (Reader.fail a >>= k) c = .error a := rfl

theorem get_bind {β : Type} (k : Cursor → Reader β) (c : Cursor) :
    StateT.run ((get : Reader Cursor) >>= k) c = StateT.run (k c) c := rfl

theorem trailing_alert : DecodeError.trailingBytes.alert = .decodeError := rfl

/-- `decode_server_key_exchange`: RFC 8422 section 5.4's body, for every input. -/
theorem decode_server_key_exchange_spec (body : Slice Std.U8) :
    tls12.messages.decode_server_key_exchange body ⦃ res =>
      Agrees SkeRel res (Reader.run decodeServerKeyExchangeBody (bs body.val)) ⦄ := by
  rw [run_eq]
  have hc0 : (⟨bs body.val, 0⟩ : Cursor) = cur (start body) := rfl
  rw [hc0]
  unfold tls12.messages.decode_server_key_exchange decodeServerKeyExchangeBody
  rw [new_eq]
  simp only [bind_ok]
  apply WP.spec_bind (u8_spec _ (start_wf body))
  rintro ⟨r1, r2⟩ h1
  cases r1 with
  | Err err =>
    obtain ⟨de, hrun, he⟩ := h1
    question
    rw [rl_err hrun]
    exact he
  | Ok ct =>
    obtain ⟨ctn, hrun, hct, hin2, hw2⟩ := h1
    question
    rw [rl_ok hrun]
    have hct' : ct.val = ctn := hct
    by_cases hnc : ctn = 3
    · have hne : (ct != tls12.messages.NAMED_CURVE) = false := by
        simp only [bne_eq_false_iff_eq]
        apply UScalar.val_eq_imp; rw [hct', hnc]; simp [tls12.messages.NAMED_CURVE]
      rw [hne]
      simp only [Bool.false_eq_true, ite_false]
      rw [ite_of_neg (by simp [Tls.Spec.Tls12.namedCurve, hnc])]
      apply WP.spec_bind (u16_spec r2 hw2)
      rintro ⟨r3, r4⟩ h3
      cases r3 with
      | Err err =>
        obtain ⟨de, hrun3, he⟩ := h3
        question; rw [rl_err hrun3]; exact he
      | Ok grp =>
        obtain ⟨gn, hrun3, hg, hin4, hw4⟩ := h3
        question; rw [rl_ok hrun3]
        apply WP.spec_bind (MessageP.vector_reads r4 1#usize 1#usize 255#usize 1 255 hw4 rfl rfl
          (by decide))
        rintro ⟨r5, r6⟩ h5
        cases r5 with
        | Err err =>
          obtain ⟨de, hrun5, he⟩ := h5
          question; rw [rl_err hrun5]; exact he
        | Ok pt =>
          obtain ⟨pb, hrun5, hpb, hin6, hw6⟩ := h5
          question; rw [rl_ok hrun5, get_bind]
          have hin : r6.input = body := by rw [hin6, hin4, hin2]; rfl
          have hw6' : r6.pos.val ≤ body.length := by rw [← hin]; exact hw6
          simp only [codec.Reader.position, bind_ok]
          apply WP.spec_bind (TlsClient.PrfP.get_range_to_spec body r6.pos hw6')
          rintro o ⟨params, rfl, hpv, hpl⟩
          simp only
          apply WP.spec_bind (u16_spec r6 hw6)
          rintro ⟨r7, r8⟩ h7
          cases r7 with
          | Err err =>
            obtain ⟨de, hrun7, he⟩ := h7
            question; rw [rl_err hrun7]; exact he
          | Ok sch =>
            obtain ⟨sn, hrun7, hs, hin8, hw8⟩ := h7
            question; rw [rl_ok hrun7]
            apply WP.spec_bind (MessageP.vector_reads r8 2#usize 0#usize 65535#usize 0 (2 ^ 16 - 1)
              hw8 rfl rfl (by decide))
            rintro ⟨r9, r10⟩ h9
            cases r9 with
            | Err err =>
              obtain ⟨de, hrun9, he⟩ := h9
              question; rw [rl_err hrun9]; exact he
            | Ok sig =>
              obtain ⟨sb, hrun9, hsb, hin10, hw10⟩ := h9
              question; rw [rl_ok hrun9]
              have hin' : r10.input = body := by rw [hin10, hin8, hin]
              apply WP.spec_bind (ends hin')
              intro r11 h11
              have hpos5 := (vector_pos hrun5).2.2.2.2.2
              have hpos9 := (vector_pos hrun9).2.2.2.2.2
              cases r11 with
              | Ok u =>
                question
                simp only [StateT.run_pure, ex_pure]
                rw [ite_of_pos h11]
                refine ⟨?_, ?_, hg, hpb, hs, hsb, ?_⟩
                · show bs params.val = (cur r6).buf.extract 0 (cur r6).pos
                  simp only [cur, hin, hpv]
                  exact Cert12P.bs_take _ _
                · have p1 := (uint_pos (w := 1) hrun).2.1
                  have p3 := (uint_pos (w := 2) hrun3).2.1
                  have p5 := (vector_pos hrun5).2.1
                  have hlw : Tls.Spec.lengthWidth 255 = 1 := by decide
                  have h0 : (cur (start body)).pos = 0 := rfl
                  have h6 : (cur r6).pos = r6.pos.val := rfl
                  show params.val.length ≤ 259
                  have := hpl
                  simp only [Slice.length] at this
                  omega
                · rw [← hsb, bs_size] at hpos9
                  show sig.val.length < _
                  omega
              | Err err =>
                obtain ⟨hne', he⟩ := h11
                question
                simp only [StateT.run_pure, ex_pure]
                rw [ite_of_neg hne']
                exact he
    · have hne : (ct != tls12.messages.NAMED_CURVE) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro he; apply hnc; rw [← hct', he]; simp [tls12.messages.NAMED_CURVE]
      rw [hne]
      simp only [ite_true, error.Error.illegal, bind_ok, WP.spec_ok]
      rw [ite_of_pos (show ctn ≠ Tls.Spec.Tls12.namedCurve by simp [Tls.Spec.Tls12.namedCurve, hnc]),
        fail_bind]
      rfl

/-! ## The checks -/

open TlsClient.SessionP (keyKind)

/-- `server_key_exchange_scheme` picks a scheme exactly when RFC 5246 section 7.4.3 lets the
key's kind sign with the code (`Tls.Spec.KeyKind.schemes12`). -/
theorem scheme12_fits (code : Std.U16) (key : x509_verify.signature.PublicKey) :
    ∃ o, tls12.server_key_exchange_scheme code key = ok o ∧
      o.isSome = (keyKind key).schemes12.contains code.val := by
  unfold tls12.server_key_exchange_scheme
  split
  case h_10 =>
    rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨none, rfl, ?_⟩
    have g : ∀ (n : Nat) (c : Std.U16), c.val = n → ¬ code = c → code.val ≠ n :=
      fun n c hc hne he => hne (UScalar.val_eq_imp _ _ (by rw [he, hc]))
    have g1 := g 0x0403 _ rfl h1
    have g2 := g 0x0503 _ rfl h2
    have g3 := g 0x0807 _ rfl h3
    have g4 := g 0x0401 _ rfl h4
    have g5 := g 0x0501 _ rfl h5
    have g6 := g 0x0601 _ rfl h6
    have g7 := g 0x0804 _ rfl h7
    have g8 := g 0x0805 _ rfl h8
    have g9 := g 0x0806 _ rfl h9
    rcases key with ⟨_ | _, _⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
      simp [keyKind, Tls.Spec.KeyKind.schemes12, *]
  all_goals
    rcases key with ⟨_ | _, _⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
      exact ⟨_, rfl, rfl⟩

/-- A signer in the specification's terms. -/
def specSigner : tls12.Signer → Tls.Spec.Tls12.Signer
  | .Ecdsa => .ecdsa
  | .Rsa => .rsa

/-- `signer_of`: the signer of a scheme, RFC 8422 section 2's. -/
theorem signer_of_spec (code : Std.U16) :
    tls12.signer_of code ⦃ o => o.map specSigner = Tls.Spec.Tls12.schemeSigner code.val ⦄ := by
  unfold tls12.signer_of
  split
  case h_10 =>
    rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
    have g : ∀ (n : Nat) (c : Std.U16), c.val = n → ¬ code = c → code.val ≠ n :=
      fun n c hc hne he => hne (UScalar.val_eq_imp _ _ (by rw [he, hc]))
    have g1 := g 0x0403 _ rfl h1
    have g2 := g 0x0503 _ rfl h2
    have g3 := g 0x0807 _ rfl h3
    have g4 := g 0x0401 _ rfl h4
    have g5 := g 0x0501 _ rfl h5
    have g6 := g 0x0601 _ rfl h6
    have g7 := g 0x0804 _ rfl h7
    have g8 := g 0x0805 _ rfl h8
    have g9 := g 0x0806 _ rfl h9
    simp only [WP.spec_ok, Option.map_none]
    unfold Tls.Spec.Tls12.schemeSigner
    split <;> first | rfl | omega
  all_goals simp only [WP.spec_ok]; rfl

/-- A suite's signer, RFC 8422 section 2's. -/
theorem signer_spec (s : tls12.CipherSuite12) :
    ∃ x, tls12.CipherSuite12.signer s = ok x ∧
      specSigner x = Tls.Spec.Tls12.suiteSigner (code12 s) := by
  cases s <;> exact ⟨_, rfl, by decide⟩

theorem signer_ne (o : Option tls12.Signer) (x : tls12.Signer) :
    core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      tls12.Signer.Insts.CoreCmpPartialEqSigner) o (some x) =
      ok (!(o.map specSigner == some (specSigner x))) := by
  rcases o with _ | y <;> cases x <;> try cases y
  all_goals simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, tls12.Signer.Insts.CoreCmpPartialEqSigner.eq,
    specSigner, tls12.Signer.read_discriminant]

/-- The schemes an offer's ClientHello lists in "signature_algorithms". -/
def schemesOf : tls12.handshake.Schemes → List Nat
  | .Offered => verify.OFFERED_SCHEMES.val.map (·.val)
  | .Link => link.hello.SCHEMES.val.map (·.val)

theorem schemes_contains (s : tls12.handshake.Schemes) (code : Std.U16) :
    tls12.handshake.Schemes.contains s code = ok ((schemesOf s).contains code.val) := by
  cases s <;> simp only [tls12.handshake.Schemes.contains, lift, bind_ok, ChecksP.contains16] <;>
    simp [schemesOf, ChecksP.nats, Array.to_slice]

/-- The groups an offer's ClientHello lists in "supported_groups". -/
def groupsOf (offer : tls12.handshake.Offer12) : List Nat :=
  (offer.groups.val.take offer.n_groups.val).map (·.val)

theorem groups_spec (offer : tls12.handshake.Offer12) (h : offer.n_groups.val ≤ 3) :
    tls12.handshake.Offer12.impl.groups offer ⦃ t => ChecksP.nats t = groupsOf offer ⦄ := by
  obtain ⟨t, ht⟩ : ∃ t, tls12.handshake.Offer12.impl.groups offer = ok t := by
    unfold tls12.handshake.Offer12.impl.groups
    simp only [lift, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get]
    split <;> simp [core.option.Option.unwrap_or_default, Shared0Slice.Insts.CoreDefaultDefault.default]
  rw [ht, WP.spec_ok]
  have hp := (Offer12P.prefix_of_get offer.groups offer.n_groups (t := t) (by
    unfold tls12.handshake.Offer12.impl.groups at ht
    simpa only [lift, bind_ok] using ht)).2 h
  simp [ChecksP.nats, groupsOf, hp]

/-! ## The agreement -/

section Agree

open TlsClient.SessionP TlsClient.AgreeP

variable {P H K E D : Type}

/-- `KeyShare::generate` for a group without ML-KEM: `generate_spec`, with the public value at most
97 octets, an uncompressed P-384 point. -/
theorem generate_ecdhe_spec {inst : provider.Provider P H K E D} {p : P} (law : GenLaw inst p)
    (g : group.NamedGroup) (hg : (specGroup g).parts.mlkem = none) (out : Array Std.U8 1665#usize) :
    group.KeyShare.generate inst p g out ⦃ x => match x.1 with
      | .Ok (sh, n) => n.val ≤ 97 ∧ sh.group = g ∧
          ∃ key, Generated inst sh (specGroup g, key) (bs (x.2.val.take n.val))
      | .Err e => e = .Provider ∧ ProviderFails inst p ⦄ := by
  unfold group.KeyShare.generate
  obtain ⟨parts, hparts, hp, -, -⟩ := TlsClient.ChecksP.ok_of_spec (parts_spec g)
  rw [hparts]; simp only [bind_ok]
  step as ⟨elen, helen⟩
  have hel : elen.val ≤ 97 := by rw [helen]; cases parts.ecdh <;> decide
  step as ⟨s, back, hs, hsl, hback⟩
  step with self_spec (law.ecdh parts.ecdh s (by omega)) as ⟨r, s1, hs1, hr, hcall⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.map_err,
      group.KeyShare.generate.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once]
    question
    first
      | exact ⟨rfl, Or.inr (Or.inl ⟨_, _, _, _, hcall⟩)⟩
      | exact ⟨trivial, Or.inr (Or.inl ⟨_, _, _, _, hcall⟩)⟩
      | exact Or.inr (Or.inl ⟨_, _, _, _, hcall⟩)
  | Ok k =>
  obtain ⟨d, hd, hpub⟩ := hr
  simp only [core.result.Result.map_err, bind_ok]
  question
  have hpe : (specGroup g).parts.ecdhe = specEcdh parts.ecdh := by rw [hp]
  have hpm : (specGroup g).parts.mlkem = parts.mlkem.map specKem := by rw [hp]
  have hpf : (specGroup g).parts.mlkemFirst = parts.mlkem_first := by rw [hp]
  have hl1 : (back s1).val.take elen.val = s1.val := by
    rw [hback]; exact front_take (by simp only [Slice.length] at hs1 hsl ⊢; omega) (by simp; omega)
  have hsz : s1.val.length = elen.val := by simp only [Slice.length] at hs1 hsl ⊢; omega
  have hgt : 1 ≤ elen.val := by rw [helen]; cases parts.ecdh <;> decide
  cases hm : parts.mlkem with
  | none =>
    dsimp only
    step as ⟨s2, back1, hs2, hs2l, hback1⟩
    step as ⟨s3, hs3⟩
    have hs3' : s3.val = s1.val := by rw [hs3]; simpa [List.slice] using hl1
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3
      (by simp only [Slice.length] at hs2l ⊢; rw [hs3']; omega) as ⟨s4, hs4⟩
    have hout : (back1 s4).val.take elen.val = s1.val := by
      rw [hback1, hs4, hs3']; exact front_take hsz (by simp; omega)
    refine ⟨hel, ⟨d, ByteArray.empty⟩, ⟨rfl, ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · intro p' hp'; rw [hparts] at hp'; obtain rfl : parts = p' := (by simpa using hp'); exact hd
    · intro p' hp'; rw [hparts] at hp'; obtain rfl : parts = p' := (by simpa using hp'); rw [hm]; trivial
    · rw [clientShare_eq (by rw [hpe]; exact hpub), hpm, hm, hout]; rfl
    · rw [hout]; simp; omega
  | some m =>
    exfalso
    rw [hpm, hm] at hg
    simp at hg

/-- `agree`: RFC 8422 section 5.10's agreement with the server's point, as `agree12`, under a
private key the provider drew. -/
theorem agree_spec12 {inst : prf.PrfProvider P H K E D} {p : P}
    (law : GenLaw inst.providerProviderInst p) (base : tls12.handshake.Base P H K E D)
    (named : group.NamedGroup) (hg : (specGroup named).parts.mlkem = none) (point : Slice Std.U8) :
    tls12.handshake.agree inst p base named point ⦃ r => match r with
      | .Ok st => ∃ w key, st = .WaitDoneOrRequest w ∧ w.base = base ∧ w.group = named ∧
          w.public_len.val ≤ 97 ∧ w.pre_master.len.val ≤ 80 ∧ w.certificate_requested = false ∧
          Tls.Spec.Tls12.agree12 (specGroup named) key (bs point.val) =
            .ok (bs (w.public.val.take w.public_len.val),
              bs (w.pre_master.bytes.val.take w.pre_master.len.val))
      | .Err e => (e = .Provider ∧ ProviderFails inst.providerProviderInst p) ∨ ∃ key a,
          Tls.Spec.Tls12.agree12 (specGroup named) key (bs point.val) = .error a ∧
            errAlert e = some a ⦄ := by
  unfold tls12.handshake.agree
  step with generate_ecdhe_spec law named hg (Array.repeat 1665#usize 0#u8) as ⟨r, drawn1, hr⟩
  cases r with
  | Err e => question; exact Or.inl hr
  | Ok v =>
    obtain ⟨sh, n⟩ := v
    obtain ⟨hn, hgrp, key, ⟨hsg, hrep⟩, hpub, hpos⟩ := hr
    question
    rw [(massert_ok _).mpr (show n ≤ tls12.handshake.MAX_ECDHE_SHARE by
      simp only [tls12.handshake.MAX_ECDHE_SHARE]; scalar_tac)]
    simp only [bind_ok]
    step with Array.to_slice_mut_spec as ⟨s, back, hs', hback⟩
    simp only [lift, bind_ok]
    step with PrfP.copy_prefix_spec _ s (Array.to_slice drawn1) as ⟨k, s2, hk, hs2⟩
    step with AgreeP.agree_spec hrep point (Array.repeat 80#usize 0#u8) as ⟨r1, a1, h1⟩
    rw [hgrp] at h1
    have hsl : s.length = 97 := by simp [Slice.length, hs']
    have hdl : (Array.to_slice drawn1).length = 1665 := by simp
    have hk' : k.val = 97 := by rw [hk, hsl, hdl]; rfl
    have hpubv : (back s2).val.take n.val = drawn1.val.take n.val := by
      rw [hback, Array.from_slice_val _ _ (by
        simp only [hs2, List.length_append, List.length_take, List.length_drop]
        have h97 : (97#usize : Std.Usize).val = 97 := rfl
        simp only [Slice.length] at hsl hdl hk' ⊢; rw [h97]; omega)]
      rw [hs2, hk']
      rw [List.take_append_of_le_length (by simp [Slice.length] at hdl ⊢; omega)]
      simp [Array.to_slice, List.take_take]
      omega
    cases hc : Tls.Spec.clientSharedSecret (specGroup named) key (bs point.val) with
    | error a =>
      rw [hc] at h1
      cases r1 with
      | Ok _ => exact h1.elim
      | Err e =>
        question
        refine Or.inr ⟨key, a, ?_, h1⟩
        unfold Tls.Spec.Tls12.agree12
        rw [hpub, hc]; rfl
    | ok z =>
      rw [hc] at h1
      cases r1 with
      | Err _ => exact h1.elim
      | Ok nz =>
        obtain ⟨hnz, hz⟩ := h1
        question
        refine ⟨_, key, rfl, rfl, rfl, hn, hnz, rfl, ?_⟩
        unfold Tls.Spec.Tls12.agree12
        rw [hpub, hc, hpubv, hz]; rfl

end Agree

/-! ## The ServerKeyExchange -/

section Handshake

open TlsClient.SessionP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.Flight12P

/-- `auth` is what the client's authenticator and the provider's signature primitives compute, on
the specification's keys that `rel` relates to the client's: `authenticate` refuses a chain with
the specification's alert, and `verify` is the verification of the scheme that
`server_key_exchange_scheme` picks, on the lengths a ServerKeyExchange has. It is `AuthLaw` with
RFC 5246 section 7.4.3's schemes in place of RFC 9846's. -/
structure AuthLaw12 {P V H K E D H' K' E' D' Pk : Type} (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H' K' E' D') (env : handshake.Env P V)
    (auth : Tls.Spec.Authentication Pk) (rel : x509_verify.signature.PublicKey → Pk → Prop) :
    Prop where
  kind : ∀ a b, rel a b → auth.kind b = keyKind a
  chain : ∀ (c : messages.Chain) (es : List Tls.Spec.CertificateEntry),
    SpansOk c.body c.spans es → es ≠ [] →
    vinst.authenticate env.config.verifier env.p c env.server env.config.time ⦃ r =>
      Steps rel (auth.authenticate (es.map (·.certData))) r ⦄
  verify : ∀ key key' code scheme content signature, rel key key' →
    tls12.server_key_exchange_scheme code key = ok (some scheme) →
    content.length ≤ 323 → signature.length < 2 ^ 16 →
    ∀ o, x509_verify.signature.PublicKey.octets key = ok o →
    inst.x509_verifysignatureVerifierInst.verify env.p scheme o content signature ⦃ b =>
      b = auth.verify key' code.val (bs content.val) (bs signature.val) ⦄

/-- `checkServerKeyExchange` once the message is framed and its body read. -/
theorem check_eq {Pk : Type} (auth : Tls.Spec.Authentication Pk) (groups schemes : List Nat)
    (suite : Nat) (chain : List ByteArray) (cr sr msg : ByteArray)
    (sk : Tls.Spec.Tls12.ServerKeyExchange) (h4 : 4 ≤ msg.size)
    (hrun : Reader.run decodeServerKeyExchangeBody (msg.extract 4 msg.size) = .ok sk) :
    Tls.Spec.Tls12.checkServerKeyExchange auth groups schemes suite chain cr sr msg =
      match Tls.Spec.NamedGroup.ofCode? sk.group with
      | none => .error .illegalParameter
      | some g =>
        (Tls.Spec.ensure (groups.contains sk.group && g.parts.mlkem.isNone) .illegalParameter).bind
          fun _ =>
        (auth.authenticate chain).bind fun k =>
        (Tls.Spec.ensure (schemes.contains sk.scheme && Tls.Spec.Tls12.schemeSigner sk.scheme ==
          some (Tls.Spec.Tls12.suiteSigner suite)) .illegalParameter).bind fun _ =>
        (Tls.Spec.ensure ((auth.kind k).schemes12.contains sk.scheme) .illegalParameter).bind
          fun _ =>
        (Tls.Spec.ensure (auth.verify k sk.scheme (cr ++ sr ++ sk.params) sk.signature)
          .decryptError).bind fun _ =>
        .ok (g, sk.point) := by
  unfold Tls.Spec.Tls12.checkServerKeyExchange
  rw [ensure_true' h4, ex_ok_bind, hrun, ex_ok_bind]
  cases Tls.Spec.NamedGroup.ofCode? sk.group <;> rfl

theorem check_err {Pk : Type} (auth : Tls.Spec.Authentication Pk) (groups schemes : List Nat)
    (suite : Nat) (chain : List ByteArray) (cr sr msg : ByteArray) (a : Tls.Spec.AlertDescription)
    (h4 : 4 ≤ msg.size)
    (hrun : Reader.run decodeServerKeyExchangeBody (msg.extract 4 msg.size) = .error a) :
    Tls.Spec.Tls12.checkServerKeyExchange auth groups schemes suite chain cr sr msg = .error a := by
  unfold Tls.Spec.Tls12.checkServerKeyExchange
  rw [ensure_true' h4, ex_ok_bind, hrun]
  rfl

/-- RFC 5246 section 7.4.3's signed content. -/
theorem signed_content_spec {P H K E D : Type} (inst : provider.Provider P H K E D)
    (b : tls12.handshake.Base P H K E D) (params : Slice Std.U8) (h : params.length ≤ 259) :
    tls12.handshake.signed_content inst b params ⦃ v =>
      v.val = b.client_random.val ++ b.server_random.val ++ params.val ⦄ := by
  unfold tls12.handshake.signed_content
  simp only [lift, bind_ok]
  have hcr : (Array.to_slice b.client_random).val.length = 32 := by simp [Array.to_slice]
  have hsr : (Array.to_slice b.server_random).val.length = 32 := by simp [Array.to_slice]
  step with extend_max (alloc.vec.Vec.new Std.U8) (Array.to_slice b.client_random) (by
    simp [alloc.vec.Vec.new]; scalar_tac) as ⟨c1, hc1⟩
  step with extend_max c1 (Array.to_slice b.server_random) (by
    rw [hc1]; simp [alloc.vec.Vec.new]; scalar_tac) as ⟨c2, hc2⟩
  step with extend_max c2 params (by
    rw [hc2, hc1]; simp [alloc.vec.Vec.new, hcr, hsr]; simp only [Slice.length] at h; scalar_tac)
    as ⟨c3, hc3⟩
  rw [hc3, hc2, hc1]
  simp [alloc.vec.Vec.new, Array.to_slice]

variable {P V H K E D H' K' E' D' Pk : Type} {inst : prf.PrfProvider P H K E D}
  {vinst : verify.Authenticator V P H' K' E' D'} {env : handshake.Env P V}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

/-- The TLS 1.2 client's own refusals: a call of the provider `env.p`'s that returned `Err`, or an
error of its own that its authenticator returned. -/
def Why12 (inst : provider.Provider P H K E D) (vinst : verify.Authenticator V P H' K' E' D')
    (env : handshake.Env P V) (e : error.Error) : Prop :=
  (e = .Provider ∧ ProviderFails inst env.p) ∨ (AuthFails vinst env e ∧ LocalErr e)

/-- The specification's check of a ServerKeyExchange `msg` that a base `b` and an offer receive
after the chain `chain`. -/
def checkOf (auth : Tls.Spec.Authentication Pk) (offer : tls12.handshake.Offer12)
    (b : tls12.handshake.Base P H K E D) (chain : List ByteArray) (msg : Slice Std.U8) :
    Except Tls.Spec.AlertDescription (Tls.Spec.NamedGroup × ByteArray) :=
  Tls.Spec.Tls12.checkServerKeyExchange auth (groupsOf offer) (schemesOf offer.schemes)
    (code12 b.suite) chain (bs b.client_random.val) (bs b.server_random.val) (bs msg.val)

/-- What `server_key_exchange` leaves: on success, the group and point `checkOf` accepts, and the
public value and premaster secret of `agree12` under a key the provider drew, with `msg` absorbed;
on a refusal, the specification's alert, the client's own refusals, or the agreement's alert. -/
def SkeOut (Abs : suite.HashAlg → List Std.U8 → H → Prop) (auth : Tls.Spec.Authentication Pk)
    (F : error.Error → Prop) (offer : tls12.handshake.Offer12) (b : tls12.handshake.Base P H K E D) (m : List Std.U8)
    (chain : List ByteArray) (msg : Slice Std.U8) :
    core.result.Result (tls12.handshake.State12 P H K E D) error.Error → Prop
  | .Ok st => ∃ g point, checkOf auth offer b chain msg = .ok (g, point) ∧ ∃ w key,
      st = .WaitDoneOrRequest w ∧ specGroup w.group = g ∧
      Tls.Spec.Tls12.agree12 g key point = .ok (bs (w.public.val.take w.public_len.val),
        bs (w.pre_master.bytes.val.take w.pre_master.len.val)) ∧
      w.public_len.val ≤ 97 ∧ w.pre_master.len.val ≤ 80 ∧ w.certificate_requested = false ∧
      w.base = { b with transcript := w.base.transcript } ∧
      w.base.transcript.alg = b.transcript.alg ∧
      Abs b.transcript.alg (m ++ msg.val) w.base.transcript.hash
  | .Err e => Refused (checkOf auth offer b chain msg) e ∨ F e ∨
      ∃ g point, checkOf auth offer b chain msg = .ok (g, point) ∧ ∃ key a,
        Tls.Spec.Tls12.agree12 g key point = .error a ∧ errAlert e = some a

theorem cert_entries (chain : List ByteArray) :
    (chain.map (fun c => (⟨c, []⟩ : Tls.Spec.CertificateEntry))).map (·.certData) = chain := by
  induction chain with
  | nil => rfl
  | cons c l ih => simp only [List.map_cons, ih]

set_option maxHeartbeats 4000000 in
/-- `server_key_exchange`: RFC 8422 section 5.4's ServerKeyExchange, checked as
`checkServerKeyExchange` does, then the agreement of `agree12`. -/
theorem server_key_exchange_spec12 {auth : Tls.Spec.Authentication Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hlaw : HashLaw inst.providerProviderInst env.p Abs)
    (glaw : GenLaw inst.providerProviderInst env.p)
    (hauth : AuthLaw12 inst.providerProviderInst vinst env auth rel)
    (s : tls12.handshake.WaitKeyExchange P H K E D) (m : List Std.U8)
    (habs : Abs s.base.transcript.alg m s.base.transcript.hash) (chain : List ByteArray)
    (hsp : SpansOk (alloc.vec.Vec.deref s.certificate) s.spans (chain.map (⟨·, []⟩)))
    (hne : chain ≠ []) (offer : tls12.handshake.Offer12) (hng : offer.n_groups.val ≤ 3)
    (msg : Slice Std.U8) (hlen : m.length + msg.length < 2 ^ 64) :
    tls12.handshake.server_key_exchange inst vinst s env offer msg ⦃ r =>
      SkeOut Abs auth (Why12 inst.providerProviderInst vinst env) offer s.base m chain msg r ⦄ := by
  unfold tls12.handshake.server_key_exchange
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases h4 : 4 ≤ msg.length
  · have h4' : (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    have h4m : 4 ≤ (bs msg.val).size := by simpa [Slice.length] using h4
    simp only [h4', ite_true, bind_ok]
    have hbody : (bs msg.val).extract 4 (bs msg.val).size = bs (msg.drop 4#usize).val := by
      rw [show (msg.drop 4#usize).val = msg.val.drop 4 by simp [Slice.drop], Cert12P.bs_drop]
    step with decode_server_key_exchange_spec (msg.drop 4#usize) as ⟨r, hd⟩
    cases hrun : Reader.run decodeServerKeyExchangeBody (bs (msg.drop 4#usize).val) with
    | error a =>
      rw [hrun] at hd
      cases r with
      | Ok _ => exact hd.elim
      | Err e =>
        question
        refine Or.inl ⟨a, ?_, hd⟩
        unfold checkOf
        exact check_err _ _ _ _ _ _ _ _ _ h4m (by rw [hbody, hrun])
    | ok sk =>
      rw [hrun] at hd
      cases r with
      | Err _ => exact hd.elim
      | Ok ske =>
      obtain ⟨hpv, hpl, hgv, hptv, hsv, hsgv, hsgl⟩ := hd
      question
      have hC := check_eq auth (groupsOf offer) (schemesOf offer.schemes) (code12 s.base.suite)
        chain (bs s.base.client_random.val) (bs s.base.server_random.val) (bs msg.val) sk h4m
        (by rw [hbody, hrun])
      change checkOf auth offer s.base chain msg = _ at hC
      step with group_from_code_spec ske.group as ⟨o1, ho1⟩
      rw [hgv] at ho1
      cases o1 with
      | none =>
        simp only [tls12.handshake.illegal, error.Error.illegal, bind_ok, WP.spec_ok]
        refine Or.inl ⟨.illegalParameter, ?_, rfl⟩
        rw [hC, ← ho1]; rfl
      | some named =>
      rw [← ho1] at hC
      dsimp only [Option.map_some] at hC
      step with groups_spec offer hng as ⟨t, ht⟩
      rw [ChecksP.contains16, ht, bind_ok]
      cases hgc : (groupsOf offer).contains ske.group.val with
      | false =>
        simp only [Bool.false_eq_true, ite_false, tls12.handshake.illegal, error.Error.illegal,
          bind_ok, WP.spec_ok]
        refine Or.inl ⟨.illegalParameter, ?_, rfl⟩
        rw [hC, ← hgv, hgc]; rfl
      | true =>
      simp only [ite_true]
      obtain ⟨pp, hpp, hpq, -, -⟩ := ChecksP.ok_of_spec (parts_spec named)
      rw [hpp, bind_ok]
      cases hm : pp.mlkem with
      | some km =>
        simp only [Option.isSome_some, ite_true,
          tls12.handshake.illegal, error.Error.illegal, bind_ok, WP.spec_ok]
        refine Or.inl ⟨.illegalParameter, ?_, rfl⟩
        rw [hC, ← hgv, hgc, hpq, hm]; rfl
      | none =>
      have hnm : (specGroup named).parts.mlkem = none := by rw [hpq, hm]; rfl
      rw [← hgv, hgc, hnm] at hC
      simp only [Option.isNone_none, Bool.and_self, Hello12P.ensure_true, ok_bind'] at hC
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false,
        messages.Chain.new, bind_ok]
      step with self_spec (hauth.chain ⟨alloc.vec.Vec.deref s.certificate, s.spans⟩ _ hsp
        (by intro h0; apply hne; simpa using h0)) as ⟨r1, ha, hcall⟩
      rw [cert_entries] at ha
      cases r1 with
      | Err e =>
        question
        rcases ha with ⟨a, hx, he⟩ | hl
        · refine Or.inl ⟨a, ?_, he⟩
          rw [hC, hx]; rfl
        · exact Or.inr (Or.inl (Or.inr ⟨⟨_, hcall⟩, hl⟩))
      | Ok key =>
      obtain ⟨key', hx, hkey⟩ := ha
      question
      rw [hx, ok_bind'] at hC
      rw [schemes_contains, bind_ok]
      cases hsc : (schemesOf offer.schemes).contains ske.scheme.val with
      | false =>
        simp only [Bool.false_eq_true, ite_false, tls12.handshake.illegal, error.Error.illegal,
          bind_ok, WP.spec_ok]
        refine Or.inl ⟨.illegalParameter, ?_, rfl⟩
        rw [hC, ← hsv, hsc]; rfl
      | true =>
      simp only [ite_true]
      step with signer_of_spec ske.scheme as ⟨o2, ho2⟩
      obtain ⟨x, hxx, hxs⟩ := signer_spec s.base.suite
      rw [hxx, bind_ok, signer_ne, bind_ok, ho2, hxs]
      cases hss : (Tls.Spec.Tls12.schemeSigner ske.scheme.val ==
          some (Tls.Spec.Tls12.suiteSigner (code12 s.base.suite))) with
      | false =>
        simp only [Bool.not_false, ite_true, tls12.handshake.illegal, error.Error.illegal,
          bind_ok, WP.spec_ok]
        refine Or.inl ⟨.illegalParameter, ?_, rfl⟩
        rw [hC, ← hsv, hsc, hss]; rfl
      | true =>
      rw [← hsv, hsc, hss] at hC
      simp only [Bool.and_self, Hello12P.ensure_true, ok_bind'] at hC
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      obtain ⟨o3, ho3, hfit⟩ := scheme12_fits ske.scheme key
      rw [← hauth.kind key key' hkey] at hfit
      rw [ho3, bind_ok]
      cases o3 with
      | none =>
        simp only [tls12.handshake.illegal, error.Error.illegal, bind_ok, WP.spec_ok]
        refine Or.inl ⟨.illegalParameter, ?_, rfl⟩
        rw [hC, ← hfit]; rfl
      | some scheme =>
      rw [← hfit] at hC
      simp only [Option.isSome_some, Hello12P.ensure_true, ok_bind'] at hC
      dsimp only
      step with signed_content_spec inst.providerProviderInst s.base ske.params hpl as
        ⟨content, hcv⟩
      obtain ⟨oct, hoct⟩ : ∃ oct, x509_verify.signature.PublicKey.octets key = ok oct := by
        rcases key with _ | _ | _ | _ <;> exact ⟨_, rfl⟩
      rw [hoct, bind_ok]
      have hdc : (alloc.vec.Vec.deref content).val = content.val := by
        simp only [alloc.vec.Vec.deref, Slice.from_val]
      step with hauth.verify key key' ske.scheme scheme (alloc.vec.Vec.deref content) ske.signature
        hkey ho3 (by
          show (alloc.vec.Vec.deref content).val.length ≤ 323
          rw [hdc, hcv]; simp; simp only [Slice.length] at hpl; omega) hsgl oct hoct as ⟨b4, hb4⟩
      have hcb : bs (alloc.vec.Vec.deref content).val =
          bs s.base.client_random.val ++ bs s.base.server_random.val ++ sk.params := by
        rw [hdc, hcv, bs_append, bs_append, hpv]
      rw [hcb, hsgv] at hb4
      cases b4 with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        refine Or.inl ⟨.decryptError, ?_, rfl⟩
        rw [hC, ← hb4]; rfl
      | true =>
      rw [← hb4, Hello12P.ensure_true, ok_bind'] at hC
      simp only [ite_true]
      step with tupdate_spec hlaw habs msg hlen as ⟨t, hta, htm⟩
      apply WP.spec_mono (agree_spec12 glaw { s.base with transcript := t } named hnm ske.point)
      intro r2 h2
      rw [hptv] at h2
      cases r2 with
      | Ok st =>
        obtain ⟨w, key2, hst, hwb, hwg, hpub, hpm, hreq, hag⟩ := h2
        refine ⟨_, _, hC, w, key2, hst, by rw [hwg], hag, hpub, hpm, hreq, ?_, ?_, ?_⟩
        · rw [hwb]
        · rw [hwb]; exact hta
        · rw [hwb]; exact htm
      | Err e =>
        rcases h2 with hp | ⟨key2, a, hag, he⟩
        · exact Or.inr (Or.inl (Or.inl hp))
        · exact Or.inr (Or.inr ⟨_, _, hC, key2, a, hag, he⟩)
  · have h4' : ¬ (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    simp only [h4', ite_false, bind_ok, tls12.handshake.unexpected, error.Error.unexpected,
      WP.spec_ok]
    refine Or.inl ⟨.unexpectedMessage, ?_, rfl⟩
    unfold checkOf Tls.Spec.Tls12.checkServerKeyExchange
    rw [ensure_false' (by simpa [Slice.length] using h4), ex_err_bind]

end Handshake

end TlsClient.Ske12P
