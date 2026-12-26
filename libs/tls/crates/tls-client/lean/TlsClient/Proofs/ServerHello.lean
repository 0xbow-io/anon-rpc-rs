import TlsClient.Proofs.Finished
import TlsClient.Proofs.Hello

/-!
# The ServerHello

`server_hello` against `Tls.Spec.onServerHello`: the negotiated suite and group, the handshake
secrets over `ClientHello...ServerHello`, and the two handshake traffic keys.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.SuiteP TlsClient.ScheduleP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ChecksP TlsClient.HkdfP

variable {P V H K E D : Type}

/-! ## Codes -/

theorem group_code_spec (g : group.NamedGroup) :
    group.NamedGroup.code g ⦃ c => c.val = (specGroup g).code ⦄ := by
  cases g <;> simp [group.NamedGroup.code, specGroup, Tls.Spec.NamedGroup.code]

/-- `CipherSuite::from_code`: the suite with that code, if this client implements it. -/
theorem suite_from_code_spec (c : Std.U16) :
    suite.CipherSuite.from_code c ⦃ o => o.map specSuite = Tls.Spec.CipherSuite.ofCode? c.val ⦄ := by
  have key : ∀ s : suite.CipherSuite,
      Tls.Spec.CipherSuite.ofCode? (specSuite s).code = some (specSuite s) := by
    intro s; cases s <;> decide
  unfold suite.CipherSuite.from_code suite.CipherSuite.from_code_loop
  apply loop.spec_decr_nat (fun i : Std.Usize => 3 - i.val)
    (fun i => i.val ≤ 3 ∧ ∀ j (hj : j < 3), j < i.val →
      (specSuite (suite.CipherSuite.ALL.val[j]'(by simpa using hj))).code ≠ c.val)
  · rintro i ⟨hi, hp⟩
    unfold suite.CipherSuite.from_code_loop.body
    simp only [lift, bind_ok]
    split
    · rename_i hlt
      have hlt : i.val < 3 := by simpa [Array.to_slice] using (show i.val < (Slice.len _).val from hlt)
      step as ⟨cs, hcs⟩
      step with SuiteP.code_spec cs as ⟨i2, hi2⟩
      split
      · rename_i he
        rw [WP.spec_ok]
        dsimp only
        rw [Option.map_some, ← he, hi2, key]
      · rename_i he
        step as ⟨i3, hi3⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj hji
        by_cases hjq : j = i.val
        · subst hjq
          rw [← hcs, ← hi2]
          exact fun h => he (UScalar.val_eq_imp _ _ h)
        · exact hp j hj (by omega)
    · rename_i hge
      have hge : ¬ i.val < 3 := by simpa [Array.to_slice] using (show ¬ i.val < (Slice.len _).val from hge)
      rw [WP.spec_ok]
      dsimp only
      rw [Option.map_none]
      have h0 := hp 0 (by omega) (by omega)
      have h1 := hp 1 (by omega) (by omega)
      have h2 := hp 2 (by omega) (by omega)
      simp [suite.CipherSuite.ALL, Array.make, specSuite] at h0 h1 h2
      simp [Tls.Spec.CipherSuite.ofCode?, h0, h1, h2]
  · exact ⟨by simp, by intro j _ h; simp at h⟩

/-- `NamedGroup::from_code`: the group with that code, if this client implements it. -/
theorem group_from_code_spec (c : Std.U16) :
    group.NamedGroup.from_code c ⦃ o => o.map specGroup = Tls.Spec.NamedGroup.ofCode? c.val ⦄ := by
  have key : ∀ s : group.NamedGroup,
      Tls.Spec.NamedGroup.ofCode? (specGroup s).code = some (specGroup s) := by
    intro s; cases s <;> decide
  unfold group.NamedGroup.from_code group.NamedGroup.from_code_loop
  apply loop.spec_decr_nat (fun i : Std.Usize => 6 - i.val)
    (fun i => i.val ≤ 6 ∧ ∀ j (hj : j < 6), j < i.val →
      (specGroup (group.NamedGroup.ALL.val[j]'(by simpa using hj))).code ≠ c.val)
  · rintro i ⟨hi, hp⟩
    unfold group.NamedGroup.from_code_loop.body
    simp only [lift, bind_ok]
    split
    · rename_i hlt
      have hlt : i.val < 6 := by simpa [Array.to_slice] using (show i.val < (Slice.len _).val from hlt)
      step as ⟨cs, hcs⟩
      step with group_code_spec cs as ⟨i2, hi2⟩
      split
      · rename_i he
        rw [WP.spec_ok]
        dsimp only
        rw [Option.map_some, ← he, hi2, key]
      · rename_i he
        step as ⟨i3, hi3⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj hji
        by_cases hjq : j = i.val
        · subst hjq
          rw [← hcs, ← hi2]
          exact fun h => he (UScalar.val_eq_imp _ _ h)
        · exact hp j hj (by omega)
    · rename_i hge
      have hge : ¬ i.val < 6 := by simpa [Array.to_slice] using (show ¬ i.val < (Slice.len _).val from hge)
      rw [WP.spec_ok]
      dsimp only
      rw [Option.map_none]
      have h0 := hp 0 (by omega) (by omega)
      have h1 := hp 1 (by omega) (by omega)
      have h2 := hp 2 (by omega) (by omega)
      have h3 := hp 3 (by omega) (by omega)
      have h4 := hp 4 (by omega) (by omega)
      have h5 := hp 5 (by omega) (by omega)
      simp [group.NamedGroup.ALL, Array.make, specGroup] at h0 h1 h2 h3 h4 h5
      simp [Tls.Spec.NamedGroup.ofCode?, Tls.Spec.NamedGroup.all, h0, h1, h2, h3, h4, h5]
  · exact ⟨by simp, by intro j _ h; simp at h⟩

/-! ## The key shares -/

/-- A key share the client keeps, and the specification's private key for its group. -/
def KeptShare (inst : provider.Provider P H K E D) (sh : group.KeyShare P H K E D)
    (gk : Tls.Spec.NamedGroup × Tls.Spec.ClientKey) : Prop :=
  specGroup sh.group = gk.1 ∧ ShareRep inst gk.2 sh

/-- The shares array holds the private keys of the shares sent, in order. -/
def SharesRep (inst : provider.Provider P H K E D)
    (shares : Array (Option (group.KeyShare P H K E D)) 3#usize)
    (keys : List (Tls.Spec.NamedGroup × Tls.Spec.ClientKey)) : Prop :=
  ∃ l : List (group.KeyShare P H K E D), l.length ≤ 3 ∧
    shares.val = l.map some ++ List.replicate (3 - l.length) none ∧
    List.Forall₂ (KeptShare inst) l keys

/-- Whether a slot's share is for the group `code`. -/
def isFor (code : Nat) (o : Option (group.KeyShare P H K E D)) : Bool :=
  match o with
  | none => false
  | some s => decide ((specGroup s.group).code = code)

theorem is_for_spec (inst : provider.Provider P H K E D) (o : Option (group.KeyShare P H K E D))
    (code : Std.U16) : handshake.is_for inst o code ⦃ b => b = isFor code.val o ⦄ := by
  unfold handshake.is_for isFor
  cases o with
  | none => rw [WP.spec_ok]
  | some s =>
    simp only [group.KeyShare.impl.group, bind_ok]
    step with group_code_spec s.group as ⟨i, hi⟩
    rw [decide_eq_decide, ← hi]
    exact ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩

theorem find_kept {inst : provider.Provider P H K E D} (code : Nat) :
    ∀ {l : List (group.KeyShare P H K E D)} {keys : List (Tls.Spec.NamedGroup × Tls.Spec.ClientKey)},
    List.Forall₂ (KeptShare inst) l keys →
    match (l.map some).find? (isFor code), keys.find? (·.1.code = code) with
    | some (some sh), some gk => KeptShare inst sh gk
    | none, none => True
    | _, _ => False := by
  intro l keys h
  induction h with
  | nil => simp
  | @cons a b l keys hab _ ih =>
    simp only [List.map_cons, List.find?_cons, isFor]
    rw [hab.1]
    by_cases hc : b.1.code = code
    · simp only [hc, decide_true]; exact hab
    · simp only [hc, decide_false]; exact ih

/-- `take_share`: the private key of the group the server chose. -/
theorem take_share_spec {inst : provider.Provider P H K E D}
    {shares : Array (Option (group.KeyShare P H K E D)) 3#usize}
    {keys : List (Tls.Spec.NamedGroup × Tls.Spec.ClientKey)} (h : SharesRep inst shares keys)
    (code : Std.U16) :
    handshake.take_share inst shares code ⦃ o =>
      match o, keys.find? (·.1.code = code.val) with
      | some sh, some gk => KeptShare inst sh gk
      | none, none => True
      | _, _ => False ⦄ := by
  have h3 : group.MAX_KEY_SHARES.val = 3 := by simp [group.MAX_KEY_SHARES]
  unfold handshake.take_share handshake.take_share_loop
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val ≤ 3 ∧
    shares.val.find? (isFor code.val) = if h : i.val < 3 then some (shares.val[i.val]'(by simpa using h))
      else none)
  · apply loop.spec_decr_nat (fun i : Std.Usize => 3 - i.val)
      (fun i => i.val ≤ 3 ∧ (shares.val.take i.val).find? (isFor code.val) = none)
    · rintro i ⟨hi, hp⟩
      unfold handshake.take_share_loop.body
      split
      · rename_i hlt
        have hlt : i.val < 3 := by rw [← h3]; exact hlt
        have hlt' : i.val < shares.val.length := by simpa using hlt
        step as ⟨o, ho⟩
        simp only [core.option.Option.as_ref, bind_ok]
        step with is_for_spec inst o code as ⟨b, hb⟩
        have hs : shares.val = shares.val.take i.val ++ shares.val[i.val] :: shares.val.drop (i.val + 1) := by
          rw [← List.drop_eq_getElem_cons, List.take_append_drop]
        cases b with
        | true =>
          simp only [ite_true, WP.spec_ok]
          refine ⟨hi, ?_⟩
          rw [dif_pos hlt]
          conv_lhs => rw [hs]
          rw [List.find?_append, hp, Option.none_or, List.find?_cons, ← ho, ← hb]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          step as ⟨i1, hi1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi1, List.take_succ_eq_append_getElem hlt', List.find?_append, hp, Option.none_or,
            ← ho]
          simp [← hb]
      · rename_i hge
        have hge : ¬ i.val < 3 := by rw [← h3]; exact hge
        rw [WP.spec_ok]
        dsimp only
        rw [dif_neg hge]
        refine ⟨hi, ?_⟩
        rwa [List.take_of_length_le (by simp; omega)] at hp
    · exact ⟨by simp, by simp⟩
  · rintro i ⟨hi, hf⟩
    obtain ⟨l, hl, hsh, hall⟩ := h
    have hk := find_kept code.val hall
    have hnone : (List.replicate (3 - l.length) (none : Option (group.KeyShare P H K E D))).find?
        (isFor code.val) = none := by
      rw [List.find?_eq_none]; intro x hx; rw [List.eq_of_mem_replicate hx]; simp [isFor]
    have hfl : shares.val.find? (isFor code.val) = (l.map some).find? (isFor code.val) := by
      rw [hsh, List.find?_append, hnone, Option.or_none]
    rw [← hfl, hf] at hk
    split
    · rename_i hlt
      have hlt : i.val < 3 := by rw [← h3]; exact hlt
      rw [dif_pos hlt] at hk
      step as ⟨o, back, ho, _⟩
      rw [← ho] at hk
      cases o with
      | none => exact hk.elim
      | some sh =>
        cases hfk : keys.find? (·.1.code = code.val) with
        | none => rw [hfk] at hk; exact hk.elim
        | some gk => rw [hfk] at hk; exact hk
    · rename_i hge
      have hge : ¬ i.val < 3 := by rw [← h3]; exact hge
      rw [dif_neg hge] at hk
      rw [WP.spec_ok]
      cases hfk : keys.find? (·.1.code = code.val) with
      | none => trivial
      | some gk => rw [hfk] at hk; exact hk.elim

/-! ## The handshake secrets -/

theorem label_c_hs : Label (Array.to_slice (Array.make 12#usize [99#u8, 32#u8, 104#u8, 115#u8, 32#u8,
    116#u8, 114#u8, 97#u8, 102#u8, 102#u8, 105#u8, 99#u8])) "c hs traffic" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

theorem label_s_hs : Label (Array.to_slice (Array.make 12#usize [115#u8, 32#u8, 104#u8, 115#u8, 32#u8,
    116#u8, 114#u8, 97#u8, 102#u8, 102#u8, 105#u8, 99#u8])) "s hs traffic" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

theorem computed_bind {α β : Type} {o : Option α} {a : α} (h : o = some a)
    (f : α → Except Tls.Spec.AlertDescription β) : (Tls.Spec.computed o).bind f = f a := by
  subst h; rfl

/-- `agree`: section 7.1's Handshake Secret over the shared secret of section 7.4. -/
theorem handshake_agree_spec {inst : provider.Provider P H K E D} {p : P} (law : HmacLaw inst p)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst p Abs)
    (alg : suite.HashAlg) {sh : group.KeyShare P H K E D}
    {gk : Tls.Spec.NamedGroup × Tls.Spec.ClientKey} (hk : KeptShare inst sh gk)
    (server : Slice Std.U8) :
    handshake.agree inst p alg sh server ⦃ r => Agrees (fun (s : schedule.Secret) hs => ScheduleP.Wf s ∧ sec s = hs) r
      ((Tls.Spec.clientSharedSecret gk.1 gk.2 (bs server.val)).bind fun shared =>
        Tls.Spec.computed (Tls.Spec.handshakeSecret (specHash alg)
          (Tls.Spec.earlySecret (specHash alg) none) (some shared))) ⦄ := by
  unfold handshake.agree
  step with agree_spec hk.2 server (Array.repeat 80#usize 0#u8) as ⟨r, ss, h⟩
  rw [hk.1] at h
  cases hc : Tls.Spec.clientSharedSecret gk.1 gk.2 (bs server.val) with
  | error a =>
    rw [hc] at h
    cases r with
    | Ok _ => exact h.elim
    | Err e => question; exact h
  | ok z =>
    rw [hc] at h
    cases r with
    | Err _ => exact h.elim
    | Ok n =>
      obtain ⟨hn, hz⟩ := h
      question
      step with early_secret_spec law alg none (by simp) as ⟨early, hew, _, he⟩
      step as ⟨s, hs, hsl⟩
      step with handshake_secret_spec law hlaw alg early hew s
        (by rw [hsl]; scalar_tac) as ⟨out, how, _, ho⟩
      have hs : bs s.val = z := by rw [← hz, hs]; simp [List.slice]
      rw [he, hs] at ho
      step as ⟨_w, _hw⟩
      show Agrees _ _ (Tls.Spec.computed _)
      rw [show (Option.map (fun k : Slice Std.U8 => bs k.val) none) = none from rfl] at ho
      rw [ho]
      exact ⟨how, rfl⟩

/-- What section 7.1 derives once the suite, the group and its key share are known. -/
def keysOf (h : Tls.Spec.Hello) (m : ByteArray) (s : Tls.Spec.CipherSuite)
    (gk : Tls.Spec.NamedGroup × Tls.Spec.ClientKey) (share : ByteArray) :
    Except Tls.Spec.AlertDescription Tls.Spec.Negotiated :=
  (Tls.Spec.clientSharedSecret gk.1 gk.2 share).bind fun shared =>
  (Tls.Spec.computed (Tls.Spec.handshakeSecret s.hash (Tls.Spec.earlySecret s.hash none)
    (some shared))).bind fun hs =>
  (Tls.Spec.computed (Tls.Spec.clientHandshakeTrafficSecret s.hash hs (h.messages ++ [m]))).bind
    fun c =>
  (Tls.Spec.computed (Tls.Spec.serverHandshakeTrafficSecret s.hash hs (h.messages ++ [m]))).bind
    fun sv =>
  .ok { suite := s, group := gk.1, messages := h.messages ++ [m],
        offer := Tls.Spec.Offer.ofClientHello h.hello, handshakeSecret := hs, clientHs := c,
        serverHs := sv, alpn := none, certificateRequested := false }

/-- The end of the ServerHello's transition, once its checks have passed. -/
def helloRest (h : Tls.Spec.Hello) (m : ByteArray) (sel : Tls.Spec.ServerSelection) :
    Except Tls.Spec.AlertDescription Tls.Spec.Negotiated :=
  match Tls.Spec.CipherSuite.ofCode? sel.cipherSuite, sel.keyShare with
  | none, _ => .error .illegalParameter
  | some _, none => .error .missingExtension
  | some s, some e =>
    match h.keys.find? (·.1.code = e.group) with
    | none => .error .illegalParameter
    | some gk => keysOf h m s gk e.keyExchange

theorem onServerHello_eq (h : Tls.Spec.Hello) (m : ByteArray) (sh : Tls.Spec.ServerHello) :
    Tls.Spec.onServerHello h m sh =
      (Tls.Spec.checkServerHello (Tls.Spec.Offer.ofClientHello h.hello) h.retry sh).bind
        (helloRest h m) := by
  unfold Tls.Spec.onServerHello
  show Except.bind (Tls.Spec.checkServerHello _ _ _) _ = _
  congr 1
  funext sel
  unfold helloRest
  cases Tls.Spec.CipherSuite.ofCode? sel.cipherSuite with
  | none => rfl
  | some s =>
    cases sel.keyShare with
    | none => rfl
    | some e =>
      dsimp only
      cases h.keys.find? (·.1.code = e.group) with
      | none => rfl
      | some gk => rfl

theorem install_keys_spec {inst : provider.Provider P H K E D} {p : P}
    (law : HmacLaw inst p) (klaw : KeyLaw inst p)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst p Abs)
    (io : connection.Io P H K E D) (hcap : io.out.val.length ≤ outCap) (cs : suite.CipherSuite)
    {hs : schedule.Secret} (hw : Wf hs) {t : transcript.Transcript H} {ms : List ByteArray}
    (ht : TransRep Abs t (specSuite cs).hash ms) :
    handshake.install_handshake_keys inst p io cs hs t ⦃ x => x.2.out = io.out ∧
      x.2.ccs_sent = io.ccs_sent ∧ match x.1 with
      | .Ok (c, s) => Wf c ∧ Wf s ∧
          Tls.Spec.clientHandshakeTrafficSecret (specSuite cs).hash (sec hs) ms = some (sec c) ∧
          Tls.Spec.serverHandshakeTrafficSecret (specSuite cs).hash (sec hs) ms = some (sec s) ∧
          Live inst (specSuite cs) x.2 (sec s) (sec c) 0 0
      | .Err e => (e = .Provider ∧ ProviderFails inst p) ∧ x.2.write = io.write ⦄ := by
  unfold handshake.install_handshake_keys
  step with hash_spec cs as ⟨alg, halg⟩
  step with current_spec hlaw ht as ⟨d, hdl, hd48, hdb⟩
  simp only [lift, bind_ok]
  step with digest_bytes hd48 as ⟨th, hthl, hth⟩
  rw [← hth] at hdb
  step with derive_secret_from_hash_spec law alg hs _ th _ label_c_hs hw (by omega) as ⟨c, hcw, _, hc⟩
  step with derive_secret_from_hash_spec law alg hs _ th _ label_s_hs hw (by omega) as ⟨s, hsw, _, hs'⟩
  rw [halg, hdb] at hc hs'
  step with protection_spec law klaw cs s hsw as ⟨r1, hr1⟩
  cases r1 with
  | Err e => question; obtain ⟨q1, q2⟩ := hr1; exact ⟨trivial, trivial, q1, q2, trivial⟩
  | Ok pr =>
  question
  step with protection_spec law klaw cs c hcw as ⟨r2, hr2⟩
  cases r2 with
  | Err e => question; obtain ⟨q1, q2⟩ := hr2; exact ⟨trivial, trivial, q1, q2, trivial⟩
  | Ok pw =>
  question
  simp only [connection.Io.install_read, connection.Io.install_write, bind_ok, WP.spec_ok]
  exact ⟨trivial, trivial, hcw, hsw, hc, hs', hcap, ⟨pr, rfl, hr1⟩, ⟨pw, rfl, hr2⟩⟩

/-- The transition's end: the ServerHello joins the transcript, and the two sides' keys are
installed. -/
theorem hello_keys_spec {inst : provider.Provider P H K E D} {env : handshake.Env P V}
    (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    (io : connection.Io P H K E D) (hcap : io.out.val.length ≤ outCap) (cs : suite.CipherSuite)
    {alg : suite.HashAlg} (halg : specHash alg = (specSuite cs).hash)
    {offer : handshake.OfferData} {h : Tls.Spec.Hello}
    (hoff : ∃ o, handshake.OfferData.offer offer = ok o ∧
      offerOf o = Tls.Spec.Offer.ofClientHello h.hello)
    {t : transcript.Transcript H} (ht : TransRep Abs t (specSuite cs).hash h.messages)
    (msg : Slice Std.U8) (hshort : msg.val.length ≤ 2 ^ 32) (hfew : h.messages.length ≤ 3)
    (hm : 2 ≤ h.messages.length ∨
      (h.messages.length = 1 ∧ Tls.Spec.isHelloRetryRequest (bs msg.val) = false))
    {sh : group.KeyShare P H K E D} {gk : Tls.Spec.NamedGroup × Tls.Spec.ClientKey}
    (hk : KeptShare inst sh gk) (server : Slice Std.U8) :
    (do
      let running1 ← transcript.Transcript.update inst.TranscriptHashInst t msg
      let r2 ← handshake.agree inst env.p alg sh server
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r3, io1) ← handshake.install_handshake_keys inst env.p io cs val running1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (client_hs, server_hs) := val1
          ok (core.result.Result.Ok
            (handshake.State.WaitEncryptedExtensions (P := P) (Clause0_Hash := H)
              (Clause0_RecordKey := K) (Clause0_Ecdh := E) (Clause0_Kem := D)
            {
              suite := cs,
              group := sh.group,
              transcript := running1,
              handshake_secret := val,
              client_hs,
              server_hs,
              offer := offer,
              alpn := none,
              certificate_requested := false
            }), io1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (handshake.State P H K E D) (core.convert.FromSame error.Error) residual
          ok (r4, io1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (handshake.State P H K E D) (core.convert.FromSame error.Error) residual
        ok (r3, io)) ⦃ x => x.2.out = io.out ∧ x.2.ccs_sent = io.ccs_sent ∧
      StepsIoW (fun e i => KeyWhy inst env.p (bs msg.val) e ∧ i.write = io.write) (fun st n => ∃ k, st = .WaitEncryptedExtensions k ∧ NegRep Abs env k n ∧
          Live inst n.suite x.2 n.serverHs n.clientHs 0 0)
        (keysOf h (bs msg.val) (specSuite cs) gk (bs server.val)) io x ⦄ := by
  step with update_spec hlaw ht msg hm hshort (by omega) as ⟨t1, hta, ht1⟩
  step with handshake_agree_spec law hlaw alg hk server as ⟨r, ha⟩
  rw [halg] at ha
  unfold keysOf
  cases hc : Tls.Spec.clientSharedSecret gk.1 gk.2 (bs server.val) with
  | error a =>
    rw [hc] at ha
    cases r with
    | Ok _ => exact ha.elim
    | Err e => question; exact ⟨trivial, trivial, Or.inl ⟨⟨a, rfl, ha⟩, rfl⟩⟩
  | ok z =>
    rw [hc, ok_bind'] at ha
    rw [ok_bind']
    cases hhs : Tls.Spec.handshakeSecret (specSuite cs).hash
        (Tls.Spec.earlySecret (specSuite cs).hash none) (some z) with
    | none =>
      rw [hhs] at ha
      cases r with
      | Ok _ => exact ha.elim
      | Err e => question; exact ⟨trivial, trivial, Or.inl ⟨⟨_, rfl, ha⟩, rfl⟩⟩
    | some hs =>
      rw [hhs] at ha
      cases r with
      | Err _ => exact ha.elim
      | Ok val =>
      obtain ⟨hvw, rfl⟩ := ha
      question
      step with install_keys_spec law klaw hlaw io hcap cs hvw ht1 as ⟨r3, io1, a1, a2, a3⟩
      cases r3 with
      | Err e =>
        question
        have a3 : e = .Provider ∧ ProviderFails inst env.p ∧ io1.write = io.write := a3
        exact ⟨a1, a2, Or.inr ⟨Or.inr ⟨a3.1, a3.2.1⟩, a3.2.2⟩⟩
      | Ok cs' =>
        obtain ⟨c, s⟩ := cs'
        obtain ⟨b1, b2, b3, b4, b5⟩ := a3
        question
        refine ⟨a1, a2, ?_⟩
        rw [computed_bind rfl, computed_bind b3, computed_bind b4]
        refine ⟨_, rfl, _, rfl, ?_, b5⟩
        exact { suite := rfl, group := hk.1, trans := ht1, two := by simp; omega,
                  hsW := hvw, hs := rfl, clientW := b1, client := rfl, serverW := b2, server := rfl,
                  offer := hoff, alpn := rfl, requested := rfl }

/-! ## The client before its ServerHello -/

/-- What the client holds in `WAIT_SH` is the specification's state. After a HelloRetryRequest the
transcript already holds section 4.1's three messages, under the hash of the suite that request
fixed. -/
def PriorRep (Abs : suite.HashAlg → List Std.U8 → H → Prop) (prior : handshake.Prior P H K E D)
    (h : Tls.Spec.Hello) : Prop :=
  match prior with
  | .First ch _ => h.retry = none ∧ h.messages = [bs (alloc.vec.Vec.deref ch).val] ∧
      ch.val.length ≤ 2 ^ 32
  | .Retried t rp => ∃ r cs, h.retry = some r ∧ rp.cipher_suite.val = r.cipherSuite ∧
      rp.version.val = r.version ∧ rp.group.map (·.val) = r.selectedGroup ∧
      Tls.Spec.CipherSuite.ofCode? r.cipherSuite = some cs ∧
      TransRep Abs t cs.hash h.messages ∧ h.messages.length = 3

/-- The offer the client recorded is its ClientHello's. -/
def OfferRep (offer : handshake.OfferData) (h : Tls.Spec.Hello) : Prop :=
  ∃ o, handshake.OfferData.offer offer = ok o ∧ offerOf o = Tls.Spec.Offer.ofClientHello h.hello

theorem specSuite_code (cs : suite.CipherSuite) :
    Tls.Spec.CipherSuite.ofCode? (specSuite cs).code = some (specSuite cs) := by
  cases cs <;> decide

theorem except_inv {α β ε : Type} {m : Except ε α} {k : α → Except ε β} {b : β}
    (h : (m >>= k) = .ok b) : ∃ a, m = .ok a ∧ k a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem run_inv {α β : Type} {d : Tls.Spec.Decoder α} {k : α → Tls.Spec.Decoder β}
    {c c' : Tls.Spec.Cursor} {b : β} (h : StateT.run (d >>= k) c = .ok (b, c')) :
    ∃ a c1, StateT.run (k a) c1 = .ok (b, c') := by
  rw [run_bind] at h
  cases hd : StateT.run d c with
  | error e => rw [hd] at h; cases h
  | ok x => rw [hd] at h; exact ⟨x.1, x.2, h⟩

/-- Section 4.2.4: after a HelloRetryRequest the ServerHello repeats its cipher suite. -/
theorem retry_suite {o : Tls.Spec.Offer} {r : Tls.Spec.RetryRequest} {sh : Tls.Spec.ServerHello}
    {sel : Tls.Spec.ServerSelection} (h : Tls.Spec.checkServerHello o (some r) sh = .ok sel) :
    sel.cipherSuite = r.cipherSuite := by
  unfold Tls.Spec.checkServerHello at h
  obtain ⟨v, -, h⟩ := except_inv h
  obtain ⟨_, h1, h⟩ := except_inv h
  have h1 : sh.cipherSuite = r.cipherSuite := by
    by_contra hne
    simp [Tls.Spec.ensure, hne] at h1
  rw [← h1]
  repeat' first
    | (obtain ⟨_, _, h⟩ := except_inv h)
    | split at h
  all_goals (cases h; rfl)

/-- The ServerHello check doesn't read the request's cookie. -/
theorem retry_cookie (o : Tls.Spec.Offer) (r : Tls.Spec.RetryRequest) (sh : Tls.Spec.ServerHello) :
    Tls.Spec.checkServerHello o (some { r with cookie := none }) sh =
      Tls.Spec.checkServerHello o (some r) sh := rfl

/-- The Random of a decoded ServerHello is the message's octets 6 to 38. -/
theorem hello_random {b : ByteArray} {sh : Tls.Spec.ServerHello}
    (h : Tls.Spec.Decoder.run Tls.Spec.decodeServerHelloBody b = .ok sh) :
    34 ≤ b.size ∧ sh.random = b.extract 2 34 := by
  rw [decoder_run] at h
  unfold Tls.Spec.decodeServerHelloBody at h
  rw [run_bind, show StateT.run Tls.Spec.Decoder.u16 (⟨b, 0⟩ : Tls.Spec.Cursor) = _ from
    uint_run _ 2, take_run] at h
  by_cases h2 : 0 + 2 ≤ b.size
  swap
  · rw [ite_of_neg h2] at h; simp at h
  rw [ite_of_pos h2] at h
  simp only at h
  rw [run_bind, take_run] at h
  by_cases h3 : 0 + 2 + 32 ≤ b.size
  swap
  · rw [ite_of_neg h3] at h; simp at h
  rw [ite_of_pos h3] at h
  simp only at h
  refine ⟨by omega, ?_⟩
  split at h
  · rename_i a c hrun
    obtain ⟨_, _, hrun⟩ := run_inv hrun
    obtain ⟨_, _, hrun⟩ := run_inv hrun
    obtain ⟨_, _, hrun⟩ := run_inv hrun
    obtain ⟨_, _, hrun⟩ := run_inv hrun
    split at h
    · cases h; cases hrun; rfl
    · cases h
  · cases h

/-- A decoded ServerHello is a HelloRetryRequest exactly when its Random says so (section
4.2.3). -/
theorem hello_retry {msg : List Std.U8} {sh : Tls.Spec.ServerHello}
    (ht : (bs msg)[0]!.toNat = 2)
    (h : Tls.Spec.Decoder.run Tls.Spec.decodeServerHelloBody (bs (msg.drop 4)) = .ok sh) :
    Tls.Spec.isHelloRetryRequest (bs msg) =
      Tls.Spec.bytesEq sh.random Tls.Spec.helloRetryRequestRandom ∧ sh.random.size = 32 := by
  obtain ⟨hs, hr⟩ := hello_random h
  have hs : 38 ≤ msg.length := by simp at hs; omega
  have hex : (bs msg).extract 6 38 = sh.random := by
    rw [hr, show (34 : Nat) = 2 + 32 from rfl, ← bs_slice, show (38 : Nat) = 6 + 32 from rfl,
      ← bs_slice]
    simp [List.slice, List.drop_drop]
  refine ⟨?_, ?_⟩
  · have hfirst : ((bs msg)[0]! == UInt8.ofNat Tls.Spec.serverHelloType) = true := by
      rw [beq_iff_eq]; apply UInt8.toNat_inj.mp; rw [ht]; rfl
    rw [Tls.Spec.isHelloRetryRequest, hfirst, hex]
    simp [hs]
  · rw [← hex]; simp; omega

theorem start_spec {inst : provider.Provider P H K E D} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst p Abs)
    (alg : suite.HashAlg) (first : Slice Std.U8) (hf : first.val.length ≤ 2 ^ 32) :
    transcript.start inst p alg first ⦃ t => t.alg = alg ∧
      TransRep Abs t (specHash alg) [bs first.val] ⦄ := by
  unfold transcript.start
  step with hlaw.new alg as ⟨h, hh⟩
  step with hlaw.update alg [] h first hh (by simpa using slice_lt first) as ⟨h1, hh1⟩
  exact ⟨rfl, first.val, by simpa using hh1, by simpa using hf, by
    simp [Tls.Spec.transcriptMessages, Tls.Spec.concatAll]⟩

/-- `server_hello` past the decoder, with the transcript that `startT` gives for the suite. -/
theorem hello_checked_spec {inst : provider.Provider P H K E D} {env : handshake.Env P V}
    (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    (io : connection.Io P H K E D) (hcap : io.out.val.length ≤ outCap)
    {w : handshake.WaitServerHello P H K E D} {h : Tls.Spec.Hello}
    (hoff : OfferRep w.offer h) (hshares : SharesRep inst w.shares h.keys)
    (msg : Slice Std.U8) (hshort : msg.val.length ≤ 2 ^ 32) (hfew : h.messages.length ≤ 3)
    (hm : 2 ≤ h.messages.length ∨
      (h.messages.length = 1 ∧ Tls.Spec.isHelloRetryRequest (bs msg.val) = false))
    (retry : Option checks.RetryRequest) (startT : suite.HashAlg → Result (transcript.Transcript H))
    (sh : messages.ServerHello) (b : Tls.Spec.ServerHello) (hb : HelloOk sh b)
    (hr : b.random.size = 32) (hk : helloKind b.random = .serverHello)
    (hretry : match retry, h.retry with
      | some a, some r => RetryOk a { r with cookie := none }
      | none, none => True
      | _, _ => False)
    (hstart : ∀ cs alg sel, suite.CipherSuite.hash cs = ok alg →
      Tls.Spec.checkServerHello (Tls.Spec.Offer.ofClientHello h.hello) h.retry b = .ok sel →
      Tls.Spec.CipherSuite.ofCode? sel.cipherSuite = some (specSuite cs) →
      startT alg ⦃ t => t.alg = alg ∧ TransRep Abs t (specSuite cs).hash h.messages ⦄) :
    (do
      let o ← handshake.OfferData.offer w.offer
      let r1 ← checks.check_server_hello o retry sh
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue s2 =>
        let o1 ← suite.CipherSuite.from_code s2.cipher_suite
        match o1 with
        | none =>
          let e ← error.Error.illegal error.Reason.CipherSuite
          ok (core.result.Result.Err e, io)
        | some cipher_suite =>
          match s2.key_share with
          | none =>
            ok (core.result.Result.Err (error.Error.Local
              error.AlertDescription.MissingExtension
              error.Reason.MissingKeyShare), io)
          | some p =>
            let (code, server_share) := p
            let o2 ← handshake.take_share inst w.shares code
            match o2 with
            | none =>
              let e ← error.Error.illegal error.Reason.KeyShareGroup
              ok (core.result.Result.Err e, io)
            | some share =>
              let named ← group.KeyShare.impl.group inst share
              let alg ← suite.CipherSuite.hash cipher_suite
              let running ← startT alg
              let ha ← transcript.Transcript.impl.alg inst.TranscriptHashInst running
              let b ← suite.HashAlg.Insts.CoreCmpPartialEqHashAlg.eq ha alg
              massert b
              let running1 ← transcript.Transcript.update inst.TranscriptHashInst running msg
              let r2 ← handshake.agree inst env.p alg share server_share
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (r3, io1) ←
                  handshake.install_handshake_keys inst env.p io cipher_suite val running1
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let (client_hs, server_hs) := val1
                  ok (core.result.Result.Ok
                    (handshake.State.WaitEncryptedExtensions (P := P) (Clause0_Hash := H)
                      (Clause0_RecordKey := K) (Clause0_Ecdh := E) (Clause0_Kem := D)
                    {
                      suite := cipher_suite,
                      group := named,
                      transcript := running1,
                      handshake_secret := val,
                      client_hs,
                      server_hs,
                      offer := w.offer,
                      alpn := none,
                      certificate_requested := false
                    }), io1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      (handshake.State P H K E D) (core.convert.FromSame error.Error) residual
                  ok (r4, io1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (handshake.State P H K E D) (core.convert.FromSame error.Error) residual
                ok (r3, io)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (handshake.State P H K E D) (core.convert.FromSame error.Error) residual
        ok (r2, io)) ⦃ x => x.2.out = io.out ∧ x.2.ccs_sent = io.ccs_sent ∧
      StepsIoW (fun e i => KeyWhy inst env.p (bs msg.val) e ∧ i.write = io.write) (fun st n => ∃ k, st = .WaitEncryptedExtensions k ∧ NegRep Abs env k n ∧
          Live inst n.suite x.2 n.serverHs n.clientHs 0 0)
        (Tls.Spec.onServerHello h (bs msg.val) b) io x ⦄ := by
  obtain ⟨o, ho, hof⟩ := hoff
  rw [ho, onServerHello_eq]; simp only [bind_ok]
  step with check_server_hello_spec o retry (h.retry.map fun r => { r with cookie := none }) sh b
    hb hr hk (by cases retry <;> cases hq : h.retry <;> simp_all) as ⟨r1, hc⟩
  rw [hof] at hc
  have hsame : Tls.Spec.checkServerHello (Tls.Spec.Offer.ofClientHello h.hello)
      (h.retry.map fun r => { r with cookie := none }) b =
      Tls.Spec.checkServerHello (Tls.Spec.Offer.ofClientHello h.hello) h.retry b := by
    cases h.retry with
    | none => rfl
    | some r => exact retry_cookie _ r b
  rw [hsame] at hc
  cases hck : Tls.Spec.checkServerHello (Tls.Spec.Offer.ofClientHello h.hello) h.retry b with
  | error a =>
    rw [hck] at hc
    cases r1 with
    | Ok _ => exact hc.elim
    | Err e => question; exact ⟨trivial, trivial, Or.inl ⟨⟨a, rfl, hc⟩, rfl⟩⟩
  | ok sel =>
  rw [hck] at hc
  cases r1 with
  | Err _ => exact hc.elim
  | Ok s2 =>
  question
  rw [ok_bind']
  unfold helloRest
  step with suite_from_code_spec s2.cipher_suite as ⟨o1, ho1⟩
  rw [hc.suite] at ho1
  rw [← ho1, ← hc.share]
  cases o1 with
  | none =>
    simp only [error.Error.illegal, bind_ok, WP.spec_ok]
    exact ⟨trivial, trivial, Or.inl ⟨⟨_, rfl, rfl⟩, rfl⟩⟩
  | some cs =>
  cases hks : s2.key_share with
  | none =>
    simp only [WP.spec_ok]
    exact ⟨trivial, trivial, Or.inl ⟨⟨_, rfl, rfl⟩, rfl⟩⟩
  | some pr =>
  obtain ⟨code, server⟩ := pr
  dsimp only [Option.map_some, entryOf]
  step with take_share_spec hshares code as ⟨o2, ho2⟩
  cases hf : h.keys.find? (·.1.code = code.val) with
  | none =>
    rw [hf] at ho2
    cases o2 with
    | some _ => exact ho2.elim
    | none =>
      simp only [error.Error.illegal, bind_ok, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inl ⟨⟨_, rfl, rfl⟩, rfl⟩⟩
  | some gk =>
  rw [hf] at ho2
  cases o2 with
  | none => exact ho2.elim
  | some share =>
  simp only [group.KeyShare.impl.group, bind_ok]
  obtain ⟨alg, halg⟩ : ∃ alg, suite.CipherSuite.hash cs = ok alg := by cases cs <;> exact ⟨_, rfl⟩
  have halg' := SuiteP.hash_spec cs
  rw [halg, WP.spec_ok] at halg'
  rw [halg]; simp only [bind_ok]
  step with hstart cs alg sel halg hck ho1.symm as ⟨t, hta, ht⟩
  have heq : suite.HashAlg.Insts.CoreCmpPartialEqHashAlg.eq alg alg = ok true := by
    cases alg <;> simp [suite.HashAlg.Insts.CoreCmpPartialEqHashAlg.eq]
  simp only [transcript.Transcript.impl.alg, bind_ok, hta, heq]
  rw [(massert_ok _).mpr trivial]
  simp only [bind_ok]
  exact hello_keys_spec law klaw hlaw io hcap cs halg' ⟨o, ho, hof⟩ ht msg hshort hfew hm ho2 server

theorem specHash_inj {a b : suite.HashAlg} (h : specHash a = specHash b) : a = b := by
  have hl := congrArg Sha2.Spec.HashFunction.L h
  cases a <;> cases b <;> first | rfl | (exact absurd hl (by decide))

/-- `server_hello` on a ServerHello that is not a HelloRetryRequest, past the decoder: section
4.2.3's checks, the key agreement of section 7.4 and the handshake keys of section 7.1. -/
theorem server_hello_plain_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    (io : connection.Io P H K E D) (hcap : io.out.val.length ≤ outCap)
    {w : handshake.WaitServerHello P H K E D} {h : Tls.Spec.Hello}
    (hoff : OfferRep w.offer h) (hshares : SharesRep inst w.shares h.keys)
    (hprior : PriorRep Abs w.prior h)
    (msg : Slice Std.U8) (hw : Whole msg.val) (ht : (bs msg.val)[0]!.toNat = 2)
    (hhrr : Tls.Spec.isHelloRetryRequest (bs msg.val) = false) :
    handshake.server_hello inst vinst w env io msg ⦃ x =>
      x.2.out = io.out ∧ x.2.ccs_sent = io.ccs_sent ∧
      StepsIoW (fun e i => KeyWhy inst env.p (bs msg.val) e ∧ i.write = io.write) (fun st n => ∃ k, st = .WaitEncryptedExtensions k ∧ NegRep Abs env k n ∧
          Live inst n.suite x.2 n.serverHs n.clientHs 0 0)
        ((Tls.Spec.decoded (Tls.Spec.decodeMessage 2 Tls.Spec.decodeServerHelloBody
          (bs msg.val))).bind fun b => Tls.Spec.onServerHello h (bs msg.val) b)
        io x ⦄ := by
  rw [decode_whole 2 _ msg.val hw ht]
  unfold handshake.server_hello
  step with body_spec msg hw as ⟨s, hs⟩
  rw [← hs]
  step with decode_server_hello_spec s as ⟨r, hd⟩
  cases r with
  | Err e =>
    question
    exact ⟨trivial, trivial, (steps_decodeW (W := KeyWhy inst env.p (bs msg.val)) _ hd (fun hl hq =>
      Or.inl (Or.inl ⟨hl, ht, fun b hb => hq b (whole_run hw ht hs hb)⟩))).same io rfl⟩
  | Ok sh =>
  obtain ⟨b, hrun, hb⟩ := hd
  question
  rw [hrun]
  obtain ⟨hr1, hr2⟩ := hello_retry ht (hs ▸ hrun)
  have hbr : Tls.Spec.bytesEq b.random Tls.Spec.helloRetryRequestRandom = false := by
    rw [← hr1, hhrr]
  have hk : helloKind b.random = .serverHello := by
    unfold helloKind; rw [hbr]; rfl
  rw [hb.retry, hbr]
  simp only [Bool.false_eq_true, ite_false, decoded_ok]
  cases hp : w.prior with
  | First ch at' =>
    rw [hp] at hprior
    obtain ⟨q1, q2, q3⟩ := hprior
    refine hello_checked_spec law klaw hlaw io hcap hoff hshares msg hw.short (by rw [q2]; simp)
      (Or.inr ⟨by rw [q2]; rfl, hhrr⟩) none
      (fun alg => transcript.start inst env.p alg (alloc.vec.Vec.deref ch)) sh b hb hr2 hk
      (by rw [q1]; trivial) ?_
    intro cs alg sel halg _ _
    have halg' := SuiteP.hash_spec cs
    rw [halg, WP.spec_ok] at halg'
    rw [← halg', q2]
    exact start_spec hlaw alg _ (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using q3)
  | Retried t rp =>
    rw [hp] at hprior
    obtain ⟨r, cs', q1, q2, q3, q4, q5, q6, q7⟩ := hprior
    have key := hello_checked_spec law klaw hlaw io hcap hoff hshares msg hw.short (by omega) (Or.inl (by omega))
      (some { cipher_suite := rp.cipher_suite, version := rp.version, group := rp.group,
              cookie := none })
      (fun _ => ok t) sh b hb hr2 hk (by rw [q1]; exact ⟨q2, q3, q4, rfl⟩) ?_
    · simp only [bind_ok] at key ⊢
      exact key
    intro cs alg sel halg hck hcs
    rw [q1] at hck
    rw [retry_suite hck, q5] at hcs
    obtain rfl := Option.some.inj hcs
    have halg' := SuiteP.hash_spec cs
    rw [halg, WP.spec_ok] at halg'
    rw [WP.spec_ok]
    refine ⟨?_, q6⟩
    exact specHash_inj (q6.alg.trans halg'.symm)

end TlsClient.SessionP
