import TlsClient.Proofs.DualOctets
import TlsClient.Proofs.Checks

/-!
# From the TLS 1.3 offer to the sent offer

The TLS 1.3 code of the dual and link clients checks the server's messages against the TLS 1.3
offer, while the specification's client checks them against the ClientHello it sent, which also
offers TLS 1.2: more suites, TLS 1.2 in `supported_versions`, and extension types `X` that the
TLS 1.3 offer lacks (`D12`: `ec_point_formats` (11) and `extended_master_secret` (23) for the dual
client). `OfferSimX X o o'` is that relation, and `step_sim` shows that the TLS 1.3 client's steps
under `o` are the specification's under `o'`, but for two named alternatives: a message with an
extension of `X` (`ExtMsgX`), which the TLS 1.3 offer refuses with `unsupported_extension`, and a
ServerHello that selects a TLS 1.2 suite (`SuiteMsg`), which both refuse. `run_sim`, `rejects_sim`
and `ends_sim` lift that to the server's octets, but for a HelloRetryRequest in the first `WAIT_SH`
(`EscRun`), which the client takes before its TLS 1.3 code runs. The dual client's relations are
the abbreviations at `D12` at the end.
-/

namespace TlsClient.DualP

open Tls.Spec

variable {X : Nat → Prop}

/-- The dual offer `o'` is the TLS 1.3 offer `o` with TLS 1.2's suites, version and extensions. -/
structure OfferSimX (X : Nat → Prop) (o o' : Offer) : Prop where
  sid : o'.legacySessionId = o.legacySessionId
  suites : ∀ x ∈ o.cipherSuites, x ∈ o'.cipherSuites
  suites12 : ∀ x ∈ o'.cipherSuites, x ∉ o.cipherSuites → CipherSuite.ofCode? x = none
  versions : ∀ v, tls13 ≤ v → (v ∈ o'.versions ↔ v ∈ o.versions)
  groups : o'.supportedGroups = o.supportedGroups
  shares : o'.keyShareGroups = o.keyShareGroups
  psk : o'.pskCount = o.pskCount
  modes : o'.pskModes = o.pskModes
  ext : ∀ t ∈ o.extensionTypes, t ∈ o'.extensionTypes
  ext12 : ∀ t ∈ o'.extensionTypes, t ∉ o.extensionTypes → X t

theorem OfferSimX.refl (X : Nat → Prop) (o : Offer) : OfferSimX X o o :=
  ⟨rfl, fun _ h => h, fun _ h h' => absurd h h', fun _ _ => Iff.rfl, rfl, rfl, rfl, rfl,
    fun _ h => h, fun _ h h' => absurd h h'⟩

/-- An extension type that only the dual offer has. -/
def ExtX (X : Nat → Prop) (vs : List ExtensionValue) : Prop := ∃ e ∈ vs, X e.type

theorem all_ext {o o' : Offer} (hs : OfferSimX X o o') (p : ExtensionValue → Bool)
    (vs : List ExtensionValue) :
    (vs.all fun e => o.extensionTypes.contains e.type || p e) = true →
      (vs.all fun e => o'.extensionTypes.contains e.type || p e) = true := by
  simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem]
  intro h e he
  rcases h e he with h | h
  · exact Or.inl (hs.ext _ h)
  · exact Or.inr h

theorem all_ext_false {o o' : Offer} (hs : OfferSimX X o o') (p : ExtensionValue → Bool)
    (vs : List ExtensionValue) :
    (vs.all fun e => o.extensionTypes.contains e.type || p e) = false →
      (vs.all fun e => o'.extensionTypes.contains e.type || p e) = false ∨ ExtX X vs := by
  intro h
  by_cases h' : (vs.all fun e => o'.extensionTypes.contains e.type || p e) = true
  · right
    simp only [List.all_eq_false, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      not_or] at h h'
    obtain ⟨e, he, h1, h2⟩ := h
    rcases h' e he with h3 | h3
    · exact ⟨e, he, hs.ext12 _ h3 h1⟩
    · exact absurd h3 (by simpa using h2)
  · left; simpa using h'

theorem versions_eq {o o' : Offer} (hs : OfferSimX X o o') (v : Nat) :
    (o'.versions.contains v && decide (v ≥ tls13)) = (o.versions.contains v && decide (v ≥ tls13)) := by
  by_cases hv : tls13 ≤ v
  · have := hs.versions v hv
    simp only [hv, decide_true, Bool.and_true, ge_iff_le]
    by_cases h : v ∈ o.versions
    · rw [List.contains_iff_mem.mpr h, List.contains_iff_mem.mpr (this.mpr h)]
    · have h' : v ∉ o'.versions := fun h' => h (this.mp h')
      simp [h, h']
  · simp [show ¬ v ≥ tls13 from hv]

/-- Section 4.2.3's common checks, with the loop as `List.all`. -/
theorem common_eq (o : Offer) (sh : ServerHello) (retry : Bool) :
    checkServerHelloCommon o sh retry =
      if bytesEq sh.legacySessionIdEcho o.legacySessionId = false then .error .illegalParameter
      else if o.cipherSuites.contains sh.cipherSuite = false then .error .illegalParameter
      else if sh.legacyCompressionMethod ≠ 0 then .error .illegalParameter
      else match findExtension ExtensionType.supportedVersions sh.extensions with
        | some (.supportedVersionsServer v) =>
          if (o.versions.contains v && decide (v ≥ tls13)) = false then .error .illegalParameter
          else if (sh.extensions.all fun e => o.extensionTypes.contains e.type ||
              (retry && decide (e.type = ExtensionType.cookie))) = true then .ok v
          else .error .unsupportedExtension
        | _ =>
          if (!downgradeSentinels.any (bytesEq (sh.random.extract 24 32))) = false then
            .error .illegalParameter
          else .error .protocolVersion := by
  unfold checkServerHelloCommon
  simp only [ChecksP.for_ensure]
  cases h1 : bytesEq sh.legacySessionIdEcho o.legacySessionId
  · rfl
  cases h2 : o.cipherSuites.contains sh.cipherSuite
  · rfl
  by_cases h3 : sh.legacyCompressionMethod = 0
  swap
  · (simp only [ensure, h3, decide_false, ne_eq, not_false_eq_true, ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false]) <;> rfl
  rw [h3]
  cases hf : findExtension ExtensionType.supportedVersions sh.extensions with
  | none => cases h4 : (!downgradeSentinels.any (bytesEq (sh.random.extract 24 32))) <;> rfl
  | some x =>
    cases x
    all_goals first
      | (cases h4 : (!downgradeSentinels.any (bytesEq (sh.random.extract 24 32))) <;> rfl)
      | (rename_i v
         dsimp only
         cases h5 : (o.versions.contains v && decide (v ≥ tls13))
         · rfl
         · cases h6 : (sh.extensions.all fun e => o.extensionTypes.contains e.type ||
               (retry && decide (e.type = ExtensionType.cookie))) <;> rfl)

theorem contains_dual {o o' : Offer} (hs : OfferSimX X o o') {x : Nat}
    (h : ¬ o.cipherSuites.contains x = false) : ¬ o'.cipherSuites.contains x = false := by
  have h' : x ∈ o.cipherSuites := by simpa using h
  simpa using hs.suites _ h'

/-- Section 4.2.3's common checks under the dual offer. -/
theorem common_ok {o o' : Offer} (hs : OfferSimX X o o') {sh : ServerHello} {retry : Bool} {v : Nat}
    (h : checkServerHelloCommon o sh retry = .ok v) : checkServerHelloCommon o' sh retry = .ok v := by
  rw [common_eq] at h ⊢
  rw [hs.sid]
  by_cases h1 : bytesEq sh.legacySessionIdEcho o.legacySessionId = false
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h ⊢
  by_cases h2 : o.cipherSuites.contains sh.cipherSuite = false
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  rw [if_neg (contains_dual hs h2)]
  by_cases h3 : sh.legacyCompressionMethod ≠ 0
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h ⊢
  cases hf : findExtension ExtensionType.supportedVersions sh.extensions with
  | none => rw [hf] at h; dsimp only at h; split_ifs at h <;> cases h
  | some x =>
    rw [hf] at h
    cases x
    case supportedVersionsServer v' =>
      dsimp only at h ⊢
      rw [versions_eq hs]
      by_cases h4 : (o.versions.contains v' && decide (v' ≥ tls13)) = false
      · rw [if_pos h4] at h; cases h
      rw [if_neg h4] at h ⊢
      by_cases h5 : (sh.extensions.all fun e => o.extensionTypes.contains e.type ||
          (retry && decide (e.type = ExtensionType.cookie))) = true
      · rw [if_pos h5] at h; rw [if_pos (all_ext hs _ _ h5)]; exact h
      · rw [if_neg h5] at h; cases h
    all_goals (dsimp only at h; split_ifs at h <;> cases h)

/-- Where the common checks refuse under the TLS 1.3 offer, they refuse with the same alert under
the dual offer, unless the ServerHello selects a TLS 1.2 suite or has extension 11 or 23. -/
theorem common_err {o o' : Offer} (hs : OfferSimX X o o') {sh : ServerHello} {retry : Bool}
    {a : AlertDescription} (h : checkServerHelloCommon o sh retry = .error a) :
    checkServerHelloCommon o' sh retry = .error a ∨
      (a = .illegalParameter ∧ sh.cipherSuite ∉ o.cipherSuites ∧ sh.cipherSuite ∈ o'.cipherSuites) ∨
      (a = .unsupportedExtension ∧ ExtX X sh.extensions) := by
  rw [common_eq] at h ⊢
  rw [hs.sid]
  by_cases h1 : bytesEq sh.legacySessionIdEcho o.legacySessionId = false
  · rw [if_pos h1] at h; left; rw [if_pos h1]; exact h
  rw [if_neg h1] at h ⊢
  by_cases h2 : o.cipherSuites.contains sh.cipherSuite = false
  · rw [if_pos h2] at h
    cases h
    by_cases h2' : o'.cipherSuites.contains sh.cipherSuite = false
    · left; rw [if_pos h2']
    · right; left
      exact ⟨rfl, by simpa using h2, by simpa using h2'⟩
  rw [if_neg h2] at h
  rw [if_neg (contains_dual hs h2)]
  by_cases h3 : sh.legacyCompressionMethod ≠ 0
  · rw [if_pos h3] at h; left; rw [if_pos h3]; exact h
  rw [if_neg h3] at h ⊢
  cases hf : findExtension ExtensionType.supportedVersions sh.extensions with
  | none => rw [hf] at h; left; exact h
  | some x =>
    rw [hf] at h
    cases x
    case supportedVersionsServer v' =>
      dsimp only at h ⊢
      rw [versions_eq hs]
      by_cases h4 : (o.versions.contains v' && decide (v' ≥ tls13)) = false
      · rw [if_pos h4] at h; left; rw [if_pos h4]; exact h
      rw [if_neg h4] at h ⊢
      by_cases h5 : (sh.extensions.all fun e => o.extensionTypes.contains e.type ||
          (retry && decide (e.type = ExtensionType.cookie))) = true
      · rw [if_pos h5] at h; cases h
      · rw [if_neg h5] at h
        cases h
        rcases all_ext_false hs _ _ (Bool.eq_false_iff.mpr h5) with h6 | h6
        · left; rw [if_neg (Bool.eq_false_iff.mp h6)]
        · right; right; exact ⟨rfl, h6⟩
    all_goals (left; exact h)

/-! ## The ServerHello -/

/-- The negotiated state with the offer `o`. -/
def setOffer (o : Offer) (n : Negotiated) : Negotiated := { n with offer := o }

/-- `n'` is `n` with a dual offer. -/
def NegSimX (X : Nat → Prop) (n n' : Negotiated) : Prop := ∃ o, n' = setOffer o n ∧ OfferSimX X n.offer o

/-- The dual client's `WAIT_SH` client: the same transcript, keys and HelloRetryRequest, and the
dual offer. -/
structure HelloSimX (X : Nat → Prop) (h h' : Hello) : Prop where
  messages : h'.messages = h.messages
  keys : h'.keys = h.keys
  retry : h'.retry = h.retry
  offer : OfferSimX X (Offer.ofClientHello h.hello) (Offer.ofClientHello h'.hello)

theorem sh_ok {o o' : Offer} (hs : OfferSimX X o o') {r : Option RetryRequest} {sh : ServerHello}
    {sel : ServerSelection} (h : checkServerHello o r sh = .ok sel) :
    checkServerHello o' r sh = .ok sel := by
  unfold checkServerHello at h ⊢
  cases hc : checkServerHelloCommon o sh false with
  | error a => rw [hc] at h; cases h
  | ok v => rw [common_ok hs hc, hs.shares, hs.psk, hs.modes]; rw [hc] at h; exact h

theorem sh_err {o o' : Offer} (hs : OfferSimX X o o') {r : Option RetryRequest} {sh : ServerHello}
    {a : AlertDescription} (h : checkServerHello o r sh = .error a) :
    checkServerHello o' r sh = .error a ∨
      (a = .illegalParameter ∧ sh.cipherSuite ∉ o.cipherSuites ∧ sh.cipherSuite ∈ o'.cipherSuites) ∨
      (a = .unsupportedExtension ∧ ExtX X sh.extensions) := by
  unfold checkServerHello at h ⊢
  cases hc : checkServerHelloCommon o sh false with
  | error a0 =>
    rw [hc] at h
    cases h
    rcases common_err hs hc with h1 | h1 | h1
    · left; rw [h1]; rfl
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  | ok v => left; rw [common_ok hs hc, hs.shares, hs.psk, hs.modes]; rw [hc] at h; exact h

theorem sh_suite {o : Offer} {r : Option RetryRequest} {sh : ServerHello} {sel : ServerSelection}
    (h : checkServerHello o r sh = .ok sel) : sel.cipherSuite = sh.cipherSuite := by
  unfold checkServerHello at h
  revert h
  generalize checkServerHelloCommon o sh false = c
  cases c <;> dsimp only [bind, Except.bind] <;> intro h
  · cases h
  revert h
  split <;> (try dsimp only) <;> (try split) <;> (try dsimp only [ensure]) <;> (repeat' split) <;>
    intro h <;> first | (cases h; rfl) | cases h

/-- After the checks, the dual client's ServerHello gives the TLS 1.3 client's state with the dual
offer. -/
theorem on_sh_map {h h' : Hello} (hs : HelloSimX X h h') {msg : ByteArray} {sh : ServerHello}
    {sel : ServerSelection} (hc : checkServerHello (Offer.ofClientHello h.hello) h.retry sh = .ok sel) :
    onServerHello h' msg sh =
      (onServerHello h msg sh).map (setOffer (Offer.ofClientHello h'.hello)) := by
  unfold onServerHello
  dsimp only
  rw [hs.messages, hs.keys, hs.retry, hc, sh_ok hs.offer hc]
  generalize Offer.ofClientHello h'.hello = O'
  generalize Offer.ofClientHello h.hello = O
  dsimp only [bind, Except.bind]
  cases CipherSuite.ofCode? sel.cipherSuite <;> cases sel.keyShare <;> dsimp only <;> try rfl
  rename_i suite e
  cases h.keys.find? (·.1.code = e.group) <;> dsimp only
  · rfl
  rename_i gk
  obtain ⟨group, key⟩ := gk
  dsimp only
  cases clientSharedSecret group key e.keyExchange <;> dsimp only
  · rfl
  rename_i shared
  cases computed (handshakeSecret suite.hash (earlySecret suite.hash none) (some shared)) <;>
    dsimp only
  · rfl
  rename_i hsec
  cases computed (clientHandshakeTrafficSecret suite.hash hsec (h.messages ++ [msg])) <;> dsimp only
  · rfl
  cases computed (serverHandshakeTrafficSecret suite.hash hsec (h.messages ++ [msg])) <;> rfl

theorem on_sh_ok {h h' : Hello} (hs : HelloSimX X h h') {msg : ByteArray} {sh : ServerHello}
    {n : Negotiated} (hn : onServerHello h msg sh = .ok n) :
    onServerHello h' msg sh = .ok (setOffer (Offer.ofClientHello h'.hello) n) := by
  cases hc : checkServerHello (Offer.ofClientHello h.hello) h.retry sh with
  | error a =>
    unfold onServerHello at hn; dsimp only at hn; rw [hc] at hn; cases hn
  | ok sel => rw [on_sh_map hs hc, hn]; rfl

theorem on_sh_err {h h' : Hello} (hs : HelloSimX X h h') {msg : ByteArray} {sh : ServerHello}
    {a : AlertDescription} (hn : onServerHello h msg sh = .error a) :
    onServerHello h' msg sh = .error a ∨
      (a = .illegalParameter ∧ CipherSuite.ofCode? sh.cipherSuite = none ∧
        sh.cipherSuite ∈ (Offer.ofClientHello h'.hello).cipherSuites ∧
        ∃ a', onServerHello h' msg sh = .error a') ∨
      (a = .unsupportedExtension ∧ ExtX X sh.extensions) := by
  cases hc : checkServerHello (Offer.ofClientHello h.hello) h.retry sh with
  | ok sel => left; rw [on_sh_map hs hc, hn]; rfl
  | error a0 =>
    have ha : a0 = a := by unfold onServerHello at hn; dsimp only at hn; rw [hc] at hn; cases hn; rfl
    subst ha
    rcases sh_err hs.offer hc with h1 | ⟨h1, h2, h3⟩ | h1
    · left; unfold onServerHello; dsimp only; rw [hs.retry, h1]; rfl
    · right; left
      have h4 := hs.offer.suites12 _ h3 h2
      refine ⟨h1, h4, h3, ?_⟩
      unfold onServerHello
      dsimp only
      cases hd : checkServerHello (Offer.ofClientHello h'.hello) h'.retry sh with
      | error a' => exact ⟨a', rfl⟩
      | ok sel =>
        refine ⟨.illegalParameter, ?_⟩
        dsimp only [bind, Except.bind]
        rw [sh_suite hd, h4]
        rfl
    · exact Or.inr (Or.inr h1)

/-! ## The messages after the ServerHello -/

theorem all_ext' {o o' : Offer} (hs : OfferSimX X o o') (vs : List ExtensionValue) :
    (vs.all fun e => o.extensionTypes.contains e.type) = true →
      (vs.all fun e => o'.extensionTypes.contains e.type) = true := by
  simp only [List.all_eq_true, List.contains_iff_mem]
  exact fun h e he => hs.ext _ (h e he)

theorem all_ext_false' {o o' : Offer} (hs : OfferSimX X o o') (vs : List ExtensionValue) :
    (vs.all fun e => o.extensionTypes.contains e.type) = false →
      (vs.all fun e => o'.extensionTypes.contains e.type) = false ∨ ExtX X vs := by
  intro h
  by_cases h' : (vs.all fun e => o'.extensionTypes.contains e.type) = true
  · right
    simp only [List.all_eq_false, List.all_eq_true, List.contains_iff_mem] at h h'
    obtain ⟨e, he, h1⟩ := h
    exact ⟨e, he, hs.ext12 _ (h' e he) h1⟩
  · left; simpa using h'

theorem ee_check_ok {o o' : Offer} (hs : OfferSimX X o o') {psk : Option Nat}
    {ee : List ExtensionValue} (h : checkEncryptedExtensions o psk ee = .ok ()) :
    checkEncryptedExtensions o' psk ee = .ok () := by
  unfold checkEncryptedExtensions at h ⊢
  simp only [ChecksP.for_ensure] at h ⊢
  by_cases ha : (ee.all fun e => o.extensionTypes.contains e.type) = true
  · rw [if_pos (all_ext' hs ee ha)]; rw [if_pos ha] at h; exact h
  · rw [if_neg ha] at h; cases h

theorem ee_check_err {o o' : Offer} (hs : OfferSimX X o o') {psk : Option Nat}
    {ee : List ExtensionValue} {a : AlertDescription}
    (h : checkEncryptedExtensions o psk ee = .error a) :
    checkEncryptedExtensions o' psk ee = .error a ∨ (a = .unsupportedExtension ∧ ExtX X ee) := by
  unfold checkEncryptedExtensions at h ⊢
  simp only [ChecksP.for_ensure] at h ⊢
  by_cases ha : (ee.all fun e => o.extensionTypes.contains e.type) = true
  · rw [if_pos (all_ext' hs ee ha)]; rw [if_pos ha] at h; exact Or.inl h
  · rw [if_neg ha] at h
    cases h
    rcases all_ext_false' hs ee (Bool.eq_false_iff.mpr ha) with h1 | h1
    · left; rw [if_neg (Bool.eq_false_iff.mp h1)]; rfl
    · exact Or.inr ⟨rfl, h1⟩

theorem on_ee_map {n : Negotiated} {o : Offer} (hs : OfferSimX X n.offer o) {alpn : List ByteArray}
    {msg : ByteArray} {ee : List ExtensionValue}
    (hc : checkEncryptedExtensions n.offer none ee = .ok ()) :
    onEncryptedExtensions alpn (setOffer o n) msg ee =
      (onEncryptedExtensions alpn n msg ee).map (setOffer o) := by
  unfold onEncryptedExtensions
  dsimp only
  rw [show (setOffer o n).offer = o from rfl, ee_check_ok hs hc, hc]
  dsimp only [bind, Except.bind]
  cases findExtension ExtensionType.alpn ee <;> (try dsimp only)
  · rfl
  rename_i x
  cases x <;> (try dsimp only) <;> try rfl
  rename_i ps
  cases ps <;> (try dsimp only [List.head?])
  · rfl
  rename_i p ps'
  cases alpn.contains p <;> rfl

theorem on_ee_err {n : Negotiated} {o : Offer} (hs : OfferSimX X n.offer o) {alpn : List ByteArray}
    {msg : ByteArray} {ee : List ExtensionValue} {a : AlertDescription}
    (h : onEncryptedExtensions alpn n msg ee = .error a) :
    onEncryptedExtensions alpn (setOffer o n) msg ee = .error a ∨
      (a = .unsupportedExtension ∧ ExtX X ee) := by
  cases hc : checkEncryptedExtensions n.offer none ee with
  | ok u => left; rw [on_ee_map hs hc, h]; rfl
  | error a0 =>
    have ha : a0 = a := by
      unfold onEncryptedExtensions at h; dsimp only at h; rw [hc] at h; cases h; rfl
    subst ha
    rcases ee_check_err hs hc with h1 | h1
    · left
      unfold onEncryptedExtensions; dsimp only
      rw [show (setOffer o n).offer = o from rfl, h1]; rfl
    · exact Or.inr h1

/-- An entry of a Certificate with extension 11 or 23. -/
def CertExtX (X : Nat → Prop) (c : Certificate) : Prop := ∃ en ∈ c.entries, ExtX X en.extensions

theorem cert_all {o o' : Offer} (hs : OfferSimX X o o') (es : List CertificateEntry) :
    (es.all fun e => e.extensions.all fun x => o.extensionTypes.contains x.type) = true →
      (es.all fun e => e.extensions.all fun x => o'.extensionTypes.contains x.type) = true := by
  intro h
  simp only [List.all_eq_true, List.contains_iff_mem] at h ⊢
  exact fun e he x hx => hs.ext _ (h e he x hx)

theorem cert_all_false {o o' : Offer} (hs : OfferSimX X o o') (c : Certificate) :
    (c.entries.all fun e => e.extensions.all fun x => o.extensionTypes.contains x.type) = false →
      (c.entries.all fun e => e.extensions.all fun x => o'.extensionTypes.contains x.type) = false ∨
        CertExtX X c := by
  intro h
  by_cases h' : (c.entries.all fun e => e.extensions.all fun x => o'.extensionTypes.contains x.type) = true
  · right
    rw [List.all_eq_false] at h
    obtain ⟨en, hen, h1⟩ := h
    rw [List.all_eq_true] at h'
    rcases all_ext_false' hs en.extensions (by simpa using h1) with h2 | h2
    · exact absurd (h' en hen) (by simp only [h2]; decide)
    · exact ⟨en, hen, h2⟩
  · left; simpa using h'

theorem on_cert_ok {n : Negotiated} {o : Offer} (hs : OfferSimX X n.offer o) {msg : ByteArray}
    {c : Certificate} {r : Negotiated × List ByteArray} (h : onCertificate n msg c = .ok r) :
    onCertificate (setOffer o n) msg c = .ok (setOffer o r.1, r.2) := by
  unfold onCertificate at h ⊢
  rw [show (setOffer o n).offer = o from rfl]
  revert h
  cases decide (c.context.size = 0) <;> cases (!c.entries.isEmpty) <;>
    dsimp only [ensure, bind, Except.bind] <;> intro h <;> try cases h
  by_cases ha : (c.entries.all fun e => e.extensions.all fun x => n.offer.extensionTypes.contains x.type) = true
  · rw [if_pos ha] at h; rw [if_pos (cert_all hs _ ha)]; cases h; rfl
  · rw [if_neg ha] at h; cases h

theorem on_cert_err {n : Negotiated} {o : Offer} (hs : OfferSimX X n.offer o) {msg : ByteArray}
    {c : Certificate} {a : AlertDescription} (h : onCertificate n msg c = .error a) :
    onCertificate (setOffer o n) msg c = .error a ∨ (a = .unsupportedExtension ∧ CertExtX X c) := by
  unfold onCertificate at h ⊢
  rw [show (setOffer o n).offer = o from rfl]
  revert h
  cases decide (c.context.size = 0) <;> cases (!c.entries.isEmpty) <;>
    dsimp only [ensure, bind, Except.bind] <;> intro h <;> try (exact Or.inl h)
  by_cases ha : (c.entries.all fun e => e.extensions.all fun x => n.offer.extensionTypes.contains x.type) = true
  · rw [if_pos ha] at h; cases h
  · rw [if_neg ha] at h
    cases h
    rcases cert_all_false hs c (Bool.eq_false_iff.mpr ha) with h1 | h1
    · left; rw [if_neg (Bool.eq_false_iff.mp h1)]; rfl
    · exact Or.inr ⟨rfl, h1⟩

theorem on_cr_map (o : Offer) (n : Negotiated) (msg : ByteArray) (cr : CertificateRequest) :
    onCertificateRequest (setOffer o n) msg cr = (onCertificateRequest n msg cr).map (setOffer o) := by
  unfold onCertificateRequest
  cases decide (cr.context.size = 0) <;>
    cases (findExtension ExtensionType.signatureAlgorithms cr.extensions).isSome <;> rfl

theorem on_cv_map {K : Type} (cfg : ClientConfig K) (o : Offer) (n : Negotiated)
    (chain : List ByteArray) (msg : ByteArray) (cv : CertificateVerify) :
    onCertificateVerify cfg (setOffer o n) chain msg cv =
      (onCertificateVerify cfg n chain msg cv).map (setOffer o) := by
  unfold onCertificateVerify
  dsimp only [bind, Except.bind, setOffer]
  cases cfg.auth.authenticate chain with
  | error a => rfl
  | ok key =>
    dsimp only
    cases cfg.signatureAlgorithms.contains cv.algorithm <;>
      cases (cfg.auth.kind key).schemes.contains cv.algorithm <;>
      cases cfg.auth.verify key cv.algorithm
        (certificateVerifyContent true (transcriptHash n.suite.hash n.messages)) cv.signature <;> rfl

theorem on_fin_eq (o : Offer) (n : Negotiated) (msg received : ByteArray) :
    onFinished (setOffer o n) msg received = onFinished n msg received := rfl

/-! ## One step of the client -/

theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem err_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε}
    (h : (x >>= f) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' => cases h; exact Or.inl rfl
  | ok a => exact Or.inr ⟨a, rfl, h⟩

theorem on_ee_ok {n : Negotiated} {o : Offer} (hs : OfferSimX X n.offer o) {alpn : List ByteArray}
    {msg : ByteArray} {ee : List ExtensionValue} {n2 : Negotiated}
    (h : onEncryptedExtensions alpn n msg ee = .ok n2) :
    onEncryptedExtensions alpn (setOffer o n) msg ee = .ok (setOffer o n2) := by
  cases hc : checkEncryptedExtensions n.offer none ee with
  | ok u => rw [on_ee_map hs hc, h]; rfl
  | error a =>
    unfold onEncryptedExtensions at h; dsimp only at h; rw [hc] at h; cases h

theorem set_self (n : Negotiated) : setOffer n.offer n = n := rfl

theorem ee_offer {n : Negotiated} {alpn : List ByteArray} {msg : ByteArray}
    {ee : List ExtensionValue} {n2 : Negotiated} (h : onEncryptedExtensions alpn n msg ee = .ok n2) :
    n2.offer = n.offer := by
  have := on_ee_ok (OfferSimX.refl (fun _ => False) n.offer) h
  rw [set_self, h] at this
  injection this with h'
  (rw [h']) <;> rfl

theorem sh_offer {h : Hello} {msg : ByteArray} {sh : ServerHello} {n : Negotiated}
    (hn : onServerHello h msg sh = .ok n) : n.offer = Offer.ofClientHello h.hello := by
  have := on_sh_ok (⟨rfl, rfl, rfl, OfferSimX.refl (fun _ => False) _⟩ : HelloSimX (fun _ => False) _ _) hn
  rw [hn] at this
  injection this with h'
  (rw [h']) <;> rfl

theorem cert_offer {n : Negotiated} {msg : ByteArray} {c : Certificate}
    {r : Negotiated × List ByteArray} (h : onCertificate n msg c = .ok r) : r.1.offer = n.offer := by
  have := on_cert_ok (OfferSimX.refl (fun _ => False) n.offer) h
  rw [set_self, h] at this
  injection this with h'
  (rw [h']) <;> rfl

theorem map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β} (h : x.map f = .ok b) :
    ∃ a, x = .ok a ∧ b = f a := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem map_err {ε α β : Type} {f : α → β} {x : Except ε α} {e : ε} :
    x.map f = .error e ↔ x = .error e := by
  cases x <;> simp [Except.map]

/-- The dual client's session for the TLS 1.3 client's: the same state, with the dual offer. -/
def SessSimX (X : Nat → Prop) : Session → Session → Prop
  | .waitSh h, .waitSh h' => HelloSimX X h h'
  | .waitEe n, .waitEe n' => NegSimX X n n'
  | .waitCertCr n, .waitCertCr n' => NegSimX X n n'
  | .waitCert n, .waitCert n' => NegSimX X n n'
  | .waitCv n c, .waitCv n' c' => NegSimX X n n' ∧ c' = c
  | .waitFinished n, .waitFinished n' => NegSimX X n n'
  | .connected e, .connected e' => e' = e
  | _, _ => False

/-- Extension 11 (`ec_point_formats`) or 23 (`extended_master_secret`) in a ServerHello, an
EncryptedExtensions or a Certificate entry: alternative 12, `Tls12ExtensionInTls13`. The dual
client offers both for TLS 1.2, and the specification checks only that a TLS 1.3 message's
extensions were offered (`checkServerHelloCommon`, `checkEncryptedExtensions` and
`onCertificate`), so at the dual hello it accepts them in all three. Section 4.2 refuses
them: "If an implementation receives an extension which it recognizes and which is not specified
for the message in which it appears, it MUST abort the handshake with an "illegal_parameter"
alert." The Rust refuses them too, so the refusal is right and only its alert,
`unsupported_extension`, departs from the RFC. -/
def ExtMsgX (X : Nat → Prop) (msg : ByteArray) : Prop :=
  (∃ sh, decodeMessage HandshakeType.serverHello decodeServerHelloBody msg = .ok sh ∧
    ExtX X sh.extensions) ∨
  (∃ ee, decodeMessage HandshakeType.encryptedExtensions decodeEncryptedExtensionsBody msg = .ok ee ∧
    ExtX X ee) ∨
  (∃ c, decodeMessage HandshakeType.certificate decodeCertificateBody msg = .ok c ∧ CertExtX X c)

/-- A ServerHello that selects one of the dual offer's TLS 1.2 suites, which the dual client's
specification refuses too. -/
def SuiteMsg {K : Type} (cfg : ClientConfig K) (s' : Session) (msg : ByteArray) : Prop :=
  ∃ h' sh, s' = .waitSh h' ∧
    decodeMessage HandshakeType.serverHello decodeServerHelloBody msg = .ok sh ∧
    CipherSuite.ofCode? sh.cipherSuite = none ∧
    sh.cipherSuite ∈ (Offer.ofClientHello h'.hello).cipherSuites ∧
    ∃ a', ∀ fresh, clientStep cfg fresh s' msg = .error a'

/-- The two named alternatives of one message. -/
def MsgAltX (X : Nat → Prop) {K : Type} (cfg : ClientConfig K) (s' : Session) (msg : ByteArray)
    (a : AlertDescription) : Prop :=
  (a = .unsupportedExtension ∧ ExtMsgX X msg) ∨ (a = .illegalParameter ∧ SuiteMsg cfg s' msg)

theorem decoded_ok {α : Type} {x : Except DecodeError α} {a : α} (h : decoded x = .ok a) :
    x = .ok a := by
  cases x <;> cases h; rfl

theorem decoded_err {α : Type} {x : Except DecodeError α} {a : AlertDescription}
    (h : decoded x = .error a) : ∃ e, x = .error e ∧ e.alert = a := by
  cases x <;> cases h; exact ⟨_, rfl, rfl⟩

theorem step_sh_eq {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey) (h : Hello)
    {msg : ByteArray} (hh : isHelloRetryRequest msg = false) :
    clientStep cfg fresh (.waitSh h) msg =
      if msg[0]!.toNat ≠ HandshakeType.serverHello then .error .unexpectedMessage
      else decoded (decodeMessage HandshakeType.serverHello decodeServerHelloBody msg) >>= fun sh =>
        onServerHello h msg sh >>= fun n => pure (.waitEe n, []) := by
  unfold clientStep
  dsimp only
  by_cases ht : msg[0]!.toNat ≠ HandshakeType.serverHello
  · (rw [if_pos ht, if_pos ht]) <;> rfl
  · rw [if_neg ht, if_neg ht]; simp only [hh, Bool.false_and]; rfl

theorem step_sh_hrr {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey) {h : Hello}
    {msg : ByteArray} (hh : isHelloRetryRequest msg = true) (hr : h.retry.isSome = true) :
    clientStep cfg fresh (.waitSh h) msg = .error .unexpectedMessage := by
  unfold clientStep
  dsimp only
  by_cases ht : msg[0]!.toNat ≠ HandshakeType.serverHello
  · rw [if_pos ht]; rfl
  · rw [if_neg ht]; simp only [hh, hr, Bool.true_and]; rfl

theorem step_sh_sim {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    {h h' : Hello} (hs : HelloSimX X h h') {msg : ByteArray}
    (hh : h.retry = none → isHelloRetryRequest msg = false) :
    (∀ x sent, clientStep cfg fresh (.waitSh h) msg = .ok (x, sent) →
      ∃ x', clientStep cfg fresh (.waitSh h') msg = .ok (x', sent) ∧ SessSimX X x x') ∧
    (∀ a, clientStep cfg fresh (.waitSh h) msg = .error a →
      clientStep cfg fresh (.waitSh h') msg = .error a ∨ MsgAltX X cfg (.waitSh h') msg a) := by
  cases hhrr : isHelloRetryRequest msg
  · rw [step_sh_eq cfg fresh h hhrr, step_sh_eq cfg fresh h' hhrr]
    by_cases ht : msg[0]!.toNat ≠ HandshakeType.serverHello
    · rw [if_pos ht, if_pos ht]
      exact ⟨fun _ _ h => (by cases h), fun _ h => Or.inl h⟩
    rw [if_neg ht, if_neg ht]
    constructor
    · intro x sent hstep
      obtain ⟨sh, hsh, hstep⟩ := ok_bind hstep
      obtain ⟨n, hn, hstep⟩ := ok_bind hstep
      cases hstep
      refine ⟨.waitEe (setOffer (Offer.ofClientHello h'.hello) n), ?_, ?_⟩
      · rw [hsh]; dsimp only [bind, Except.bind]; rw [on_sh_ok hs hn]; rfl
      · exact ⟨_, rfl, by rw [sh_offer hn]; exact hs.offer⟩
    · intro a hstep
      rcases err_bind hstep with h1 | ⟨sh, hsh, h1⟩
      · exact Or.inl (by rw [h1]; rfl)
      rcases err_bind h1 with h2 | ⟨n, hn, h2⟩
      · rcases on_sh_err hs h2 with h3 | ⟨h3, h4, h5, a', h6⟩ | ⟨h3, h4⟩
        · left; rw [hsh]; dsimp only [bind, Except.bind]; (rw [h3]) <;> rfl
        · right; right
          refine ⟨h3, h', sh, rfl, decoded_ok hsh, h4, h5, a', fun fresh => ?_⟩
          rw [step_sh_eq cfg fresh h' hhrr, if_neg ht, hsh]
          dsimp only [bind, Except.bind]
          (rw [h6]) <;> rfl
        · right; left; exact ⟨h3, Or.inl ⟨sh, decoded_ok hsh, h4⟩⟩
      · cases h2
  · have hr : h.retry.isSome = true := by
      cases hr' : h.retry
      · exact absurd (hh hr') (by simp [hhrr])
      · rfl
    have hr' : h'.retry.isSome = true := by rw [hs.retry]; exact hr
    rw [step_sh_hrr cfg fresh hhrr hr, step_sh_hrr cfg fresh hhrr hr']
    exact ⟨fun _ _ h => (by cases h), fun _ h => Or.inl h⟩

theorem step_ee_eq {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    (n : Negotiated) (msg : ByteArray) :
    clientStep cfg fresh (.waitEe n) msg =
      if msg[0]!.toNat ≠ HandshakeType.encryptedExtensions then .error .unexpectedMessage
      else decoded (decodeMessage HandshakeType.encryptedExtensions decodeEncryptedExtensionsBody
          msg) >>= fun ee =>
        onEncryptedExtensions cfg.alpn n msg ee >>= fun n2 => pure (.waitCertCr n2, []) := by
  unfold clientStep
  dsimp only
  by_cases ht : msg[0]!.toNat ≠ HandshakeType.encryptedExtensions
  · (rw [if_pos ht, if_pos ht]) <;> rfl
  · (rw [if_neg ht, if_neg ht]) <;> rfl

theorem step_ee_sim {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    {n : Negotiated} {o : Offer} (hs : OfferSimX X n.offer o) (msg : ByteArray) :
    (∀ x sent, clientStep cfg fresh (.waitEe n) msg = .ok (x, sent) →
      ∃ x', clientStep cfg fresh (.waitEe (setOffer o n)) msg = .ok (x', sent) ∧ SessSimX X x x') ∧
    (∀ a, clientStep cfg fresh (.waitEe n) msg = .error a →
      clientStep cfg fresh (.waitEe (setOffer o n)) msg = .error a ∨
        MsgAltX X cfg (.waitEe (setOffer o n)) msg a) := by
  rw [step_ee_eq, step_ee_eq]
  by_cases ht : msg[0]!.toNat ≠ HandshakeType.encryptedExtensions
  · rw [if_pos ht, if_pos ht]
    exact ⟨fun _ _ h => (by cases h), fun _ h => Or.inl h⟩
  rw [if_neg ht, if_neg ht]
  constructor
  · intro x sent hstep
    obtain ⟨ee, hee, hstep⟩ := ok_bind hstep
    obtain ⟨n2, hn, hstep⟩ := ok_bind hstep
    cases hstep
    refine ⟨.waitCertCr (setOffer o n2), ?_, ⟨o, rfl, by rw [ee_offer hn]; exact hs⟩⟩
    rw [hee]; dsimp only [bind, Except.bind]; rw [on_ee_ok hs hn]; rfl
  · intro a hstep
    rcases err_bind hstep with h1 | ⟨ee, hee, h1⟩
    · exact Or.inl (by rw [h1]; rfl)
    rcases err_bind h1 with h2 | ⟨n2, hn, h2⟩
    · rcases on_ee_err hs h2 with h3 | ⟨h3, h4⟩
      · left; rw [hee]; dsimp only [bind, Except.bind]; (rw [h3]) <;> rfl
      · right; left; exact ⟨h3, Or.inr (Or.inl ⟨ee, decoded_ok hee, h4⟩)⟩
    · cases h2

theorem step_certcr_eq {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    (n : Negotiated) (msg : ByteArray) :
    clientStep cfg fresh (.waitCertCr n) msg =
      if msg[0]!.toNat = HandshakeType.certificateRequest then
        decoded (decodeMessage HandshakeType.certificateRequest decodeCertificateRequestBody msg) >>=
          fun cr => onCertificateRequest n msg cr >>= fun n2 => pure (.waitCert n2, [])
      else if msg[0]!.toNat = HandshakeType.certificate then
        decoded (decodeMessage HandshakeType.certificate decodeCertificateBody msg) >>= fun c =>
          onCertificate n msg c >>= fun r => pure (.waitCv r.1 r.2, [])
      else .error .unexpectedMessage := by
  unfold clientStep
  dsimp only
  by_cases h1 : msg[0]!.toNat = HandshakeType.certificateRequest
  · (rw [if_pos h1, if_pos h1]) <;> rfl
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : msg[0]!.toNat = HandshakeType.certificate
    · (rw [if_pos h2, if_pos h2]) <;> rfl
    · (rw [if_neg h2, if_neg h2]) <;> rfl

theorem step_cert_eq {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    (n : Negotiated) (msg : ByteArray) :
    clientStep cfg fresh (.waitCert n) msg =
      if msg[0]!.toNat ≠ HandshakeType.certificate then .error .unexpectedMessage
      else decoded (decodeMessage HandshakeType.certificate decodeCertificateBody msg) >>= fun c =>
        onCertificate n msg c >>= fun r => pure (.waitCv r.1 r.2, []) := by
  unfold clientStep
  dsimp only
  by_cases ht : msg[0]!.toNat ≠ HandshakeType.certificate
  · (rw [if_pos ht, if_pos ht]) <;> rfl
  · (rw [if_neg ht, if_neg ht]) <;> rfl

/-- A Certificate in either state that takes one. -/
theorem cert_part {K : Type} (cfg : ClientConfig K) {n : Negotiated} {o : Offer}
    (hs : OfferSimX X n.offer o) (msg : ByteArray) :
    (∀ x sent, (decoded (decodeMessage HandshakeType.certificate decodeCertificateBody msg) >>=
        fun c => onCertificate n msg c >>= fun r => pure (Session.waitCv r.1 r.2, ([] : List ByteArray))) =
          .ok (x, sent) →
      ∃ x', (decoded (decodeMessage HandshakeType.certificate decodeCertificateBody msg) >>=
        fun c => onCertificate (setOffer o n) msg c >>= fun r =>
          pure (Session.waitCv r.1 r.2, ([] : List ByteArray))) = .ok (x', sent) ∧ SessSimX X x x') ∧
    (∀ a, (decoded (decodeMessage HandshakeType.certificate decodeCertificateBody msg) >>=
        fun c => onCertificate n msg c >>= fun r => pure (Session.waitCv r.1 r.2, ([] : List ByteArray))) =
          .error a →
      (decoded (decodeMessage HandshakeType.certificate decodeCertificateBody msg) >>=
        fun c => onCertificate (setOffer o n) msg c >>= fun r =>
          pure (Session.waitCv r.1 r.2, ([] : List ByteArray))) = .error a ∨
      (a = .unsupportedExtension ∧ ExtMsgX X msg)) := by
  constructor
  · intro x sent hstep
    obtain ⟨c, hc, hstep⟩ := ok_bind hstep
    obtain ⟨r, hr, hstep⟩ := ok_bind hstep
    cases hstep
    refine ⟨.waitCv (setOffer o r.1) r.2, ?_, ⟨⟨o, rfl, by rw [cert_offer hr]; exact hs⟩, rfl⟩⟩
    rw [hc]; dsimp only [bind, Except.bind]; rw [on_cert_ok hs hr]; rfl
  · intro a hstep
    rcases err_bind hstep with h1 | ⟨c, hc, h1⟩
    · exact Or.inl (by rw [h1]; rfl)
    rcases err_bind h1 with h2 | ⟨r, hr, h2⟩
    · rcases on_cert_err hs h2 with h3 | ⟨h3, h4⟩
      · left; rw [hc]; dsimp only [bind, Except.bind]; (rw [h3]) <;> rfl
      · right; exact ⟨h3, Or.inr (Or.inr ⟨c, decoded_ok hc, h4⟩)⟩
    · cases h2

theorem cr_offer {n : Negotiated} {msg : ByteArray} {cr : CertificateRequest} {n2 : Negotiated}
    (h : onCertificateRequest n msg cr = .ok n2) : n2.offer = n.offer := by
  have := on_cr_map n.offer n msg cr
  rw [set_self, h] at this
  injection this with h'
  (rw [h']) <;> rfl

theorem cv_offer {K : Type} {cfg : ClientConfig K} {n : Negotiated} {chain : List ByteArray}
    {msg : ByteArray} {cv : CertificateVerify} {n2 : Negotiated}
    (h : onCertificateVerify cfg n chain msg cv = .ok n2) : n2.offer = n.offer := by
  have := on_cv_map cfg n.offer n chain msg cv
  rw [set_self, h] at this
  injection this with h'
  (rw [h']) <;> rfl

theorem step_certcr_sim {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    {n : Negotiated} {o : Offer} (hs : OfferSimX X n.offer o) (msg : ByteArray) :
    (∀ x sent, clientStep cfg fresh (.waitCertCr n) msg = .ok (x, sent) →
      ∃ x', clientStep cfg fresh (.waitCertCr (setOffer o n)) msg = .ok (x', sent) ∧ SessSimX X x x') ∧
    (∀ a, clientStep cfg fresh (.waitCertCr n) msg = .error a →
      clientStep cfg fresh (.waitCertCr (setOffer o n)) msg = .error a ∨
        MsgAltX X cfg (.waitCertCr (setOffer o n)) msg a) := by
  rw [step_certcr_eq, step_certcr_eq]
  by_cases h1 : msg[0]!.toNat = HandshakeType.certificateRequest
  · rw [if_pos h1, if_pos h1]
    constructor
    · intro x sent hstep
      obtain ⟨cr, hcr, hstep⟩ := ok_bind hstep
      obtain ⟨n2, hn, hstep⟩ := ok_bind hstep
      cases hstep
      refine ⟨.waitCert (setOffer o n2), ?_, ⟨o, rfl, by rw [cr_offer hn]; exact hs⟩⟩
      rw [hcr]; dsimp only [bind, Except.bind]; rw [on_cr_map, hn]; rfl
    · intro a hstep
      left
      rcases err_bind hstep with h2 | ⟨cr, hcr, h2⟩
      · rw [h2]; rfl
      rcases err_bind h2 with h3 | ⟨n2, hn, h3⟩
      · rw [hcr]; dsimp only [bind, Except.bind]; rw [on_cr_map, h3]; rfl
      · cases h3
  rw [if_neg h1, if_neg h1]
  by_cases h2 : msg[0]!.toNat = HandshakeType.certificate
  · rw [if_pos h2, if_pos h2]
    obtain ⟨k1, k2⟩ := cert_part cfg hs msg
    exact ⟨k1, fun a h => (k2 a h).imp id (fun h => Or.inl h)⟩
  · rw [if_neg h2, if_neg h2]
    exact ⟨fun _ _ h => (by cases h), fun _ h => Or.inl h⟩

theorem step_cert_sim {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    {n : Negotiated} {o : Offer} (hs : OfferSimX X n.offer o) (msg : ByteArray) :
    (∀ x sent, clientStep cfg fresh (.waitCert n) msg = .ok (x, sent) →
      ∃ x', clientStep cfg fresh (.waitCert (setOffer o n)) msg = .ok (x', sent) ∧ SessSimX X x x') ∧
    (∀ a, clientStep cfg fresh (.waitCert n) msg = .error a →
      clientStep cfg fresh (.waitCert (setOffer o n)) msg = .error a ∨
        MsgAltX X cfg (.waitCert (setOffer o n)) msg a) := by
  rw [step_cert_eq, step_cert_eq]
  by_cases ht : msg[0]!.toNat ≠ HandshakeType.certificate
  · rw [if_pos ht, if_pos ht]
    exact ⟨fun _ _ h => (by cases h), fun _ h => Or.inl h⟩
  rw [if_neg ht, if_neg ht]
  obtain ⟨k1, k2⟩ := cert_part cfg hs msg
  exact ⟨k1, fun a h => (k2 a h).imp id (fun h => Or.inl h)⟩

theorem step_cv_eq {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    (n : Negotiated) (chain : List ByteArray) (msg : ByteArray) :
    clientStep cfg fresh (.waitCv n chain) msg =
      if msg[0]!.toNat ≠ HandshakeType.certificateVerify then .error .unexpectedMessage
      else decoded (decodeMessage HandshakeType.certificateVerify decodeCertificateVerifyBody msg) >>=
        fun cv => onCertificateVerify cfg n chain msg cv >>= fun n2 => pure (.waitFinished n2, []) := by
  unfold clientStep
  dsimp only
  by_cases ht : msg[0]!.toNat ≠ HandshakeType.certificateVerify
  · (rw [if_pos ht, if_pos ht]) <;> rfl
  · (rw [if_neg ht, if_neg ht]) <;> rfl

theorem step_cv_sim {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    {n : Negotiated} {o : Offer} (hs : OfferSimX X n.offer o) (chain : List ByteArray)
    (msg : ByteArray) :
    (∀ x sent, clientStep cfg fresh (.waitCv n chain) msg = .ok (x, sent) →
      ∃ x', clientStep cfg fresh (.waitCv (setOffer o n) chain) msg = .ok (x', sent) ∧
        SessSimX X x x') ∧
    (∀ a, clientStep cfg fresh (.waitCv n chain) msg = .error a →
      clientStep cfg fresh (.waitCv (setOffer o n) chain) msg = .error a) := by
  rw [step_cv_eq, step_cv_eq]
  by_cases ht : msg[0]!.toNat ≠ HandshakeType.certificateVerify
  · rw [if_pos ht, if_pos ht]
    exact ⟨fun _ _ h => (by cases h), fun _ h => h⟩
  rw [if_neg ht, if_neg ht]
  constructor
  · intro x sent hstep
    obtain ⟨cv, hcv, hstep⟩ := ok_bind hstep
    obtain ⟨n2, hn, hstep⟩ := ok_bind hstep
    cases hstep
    refine ⟨.waitFinished (setOffer o n2), ?_, ⟨o, rfl, by rw [cv_offer hn]; exact hs⟩⟩
    rw [hcv]; dsimp only [bind, Except.bind]; rw [on_cv_map, hn]; rfl
  · intro a hstep
    rcases err_bind hstep with h2 | ⟨cv, hcv, h2⟩
    · rw [h2]; rfl
    rcases err_bind h2 with h3 | ⟨n2, hn, h3⟩
    · rw [hcv]; dsimp only [bind, Except.bind]; rw [on_cv_map, h3]; rfl
    · cases h3

theorem step_fin_eq {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    (o : Offer) (n : Negotiated) (msg : ByteArray) :
    clientStep cfg fresh (.waitFinished (setOffer o n)) msg =
      clientStep cfg fresh (.waitFinished n) msg := rfl

/-- One step of the TLS 1.3 client is the dual client's, but for the named alternatives, and a
HelloRetryRequest in the first `WAIT_SH`, which the dual client handles before. -/
theorem step_sim {K : Type} (cfg : ClientConfig K) (fresh : NamedGroup → ClientKey)
    {s s' : Session} (hs : SessSimX X s s') {msg : ByteArray}
    (hh : ∀ h, s = .waitSh h → h.retry = none → isHelloRetryRequest msg = false) :
    (∀ x sent, clientStep cfg fresh s msg = .ok (x, sent) →
      ∃ x', clientStep cfg fresh s' msg = .ok (x', sent) ∧ SessSimX X x x') ∧
    (∀ a, clientStep cfg fresh s msg = .error a →
      clientStep cfg fresh s' msg = .error a ∨ MsgAltX X cfg s' msg a) := by
  cases s <;> cases s' <;> simp only [SessSimX] at hs
  · exact step_sh_sim cfg fresh hs (hh _ rfl)
  · obtain ⟨o, rfl, ho⟩ := hs; exact step_ee_sim cfg fresh ho msg
  · obtain ⟨o, rfl, ho⟩ := hs; exact step_certcr_sim cfg fresh ho msg
  · obtain ⟨o, rfl, ho⟩ := hs; exact step_cert_sim cfg fresh ho msg
  · obtain ⟨⟨o, rfl, ho⟩, rfl⟩ := hs
    obtain ⟨k1, k2⟩ := step_cv_sim cfg fresh ho _ msg
    exact ⟨k1, fun a h => Or.inl (k2 a h)⟩
  · obtain ⟨o, rfl, ho⟩ := hs
    rw [step_fin_eq]
    constructor
    · intro x sent hstep
      refine ⟨x, hstep, ?_⟩
      unfold clientStep at hstep
      dsimp only at hstep
      revert hstep
      by_cases ht : msg[0]!.toNat ≠ HandshakeType.finished
      · rw [if_pos ht]; intro h; cases h
      rw [if_neg ht]
      intro hstep
      obtain ⟨f, -, hstep⟩ := ok_bind hstep
      obtain ⟨r, -, hstep⟩ := ok_bind hstep
      cases hstep
      rfl
    · exact fun _ h => Or.inl h
  · subst hs
    exact ⟨fun x sent h => ⟨x, h, by unfold clientStep at h; cases h⟩, fun _ h => Or.inl h⟩

/-! ## Records -/

theorem sim_server {s s' : Session} (hs : SessSimX X s s') : s'.serverSecret = s.serverSecret := by
  cases s <;> cases s' <;> simp only [SessSimX] at hs <;> first
    | rfl
    | (obtain ⟨o, rfl, -⟩ := hs; rfl)
    | (obtain ⟨⟨o, rfl, -⟩, rfl⟩ := hs; rfl)
    | (subst hs; rfl)

theorem sim_client {s s' : Session} (hs : SessSimX X s s') : s'.clientSecret = s.clientSecret := by
  cases s <;> cases s' <;> simp only [SessSimX] at hs <;> first
    | rfl
    | (obtain ⟨o, rfl, -⟩ := hs; rfl)
    | (obtain ⟨⟨o, rfl, -⟩, rfl⟩ := hs; rfl)
    | (subst hs; rfl)

theorem sim_handshaking {s s' : Session} (hs : SessSimX X s s') : s'.handshaking = s.handshaking := by
  cases s <;> cases s' <;> simp only [SessSimX] at hs <;> rfl

/-- The dual client's connection for the TLS 1.3 client's. -/
structure ConnSimX (X : Nat → Prop) (c c' : Connection) : Prop where
  session : SessSimX X c.session c'.session
  seq : c'.seq = c.seq
  pending : c'.pending = c.pending
  received : c'.received = c.received
  closed : c'.closed = c.closed

theorem sim_open {c c' : Connection} (hc : ConnSimX X c c') (r : Record) :
    c'.openRecord r = c.openRecord r := by
  unfold Connection.openRecord
  rw [sim_server hc.session, hc.seq]

/-! ## Messages, records and runs -/

/-- No HelloRetryRequest in the first `WAIT_SH`. -/
def NoHrr (s : Session) (msg : ByteArray) : Prop :=
  ∀ h, s = .waitSh h → h.retry = none → isHelloRetryRequest msg = false

theorem takes_sim {K : Type} {cfg : ClientConfig K} {s s' s1 : Session} {msg : ByteArray}
    (hs : SessSimX X s s') (ht : Takes cfg s msg s1) (hh : NoHrr s msg) :
    ∃ s1', Takes cfg s' msg s1' ∧ SessSimX X s1 s1' := by
  cases ht with
  | handshake fresh h =>
    obtain ⟨x', h', hx⟩ := (step_sim cfg fresh hs hh).1 _ _ h
    exact ⟨x', .handshake fresh h', hx⟩
  | post h =>
    cases s' <;> simp only [SessSimX] at hs
    subst hs
    exact ⟨_, .post h, rfl⟩
  | update h hu =>
    cases s' <;> simp only [SessSimX] at hs
    subst hs
    exact ⟨_, .update h hu, rfl⟩

theorem refuses_msg_sim {K : Type} {cfg : ClientConfig K} {s s' : Session} {msg : ByteArray}
    {a : AlertDescription} (hs : SessSimX X s s') (hr : RefusesMessage cfg s msg a)
    (hh : NoHrr s msg) : RefusesMessage cfg s' msg a ∨ MsgAltX X cfg s' msg a := by
  by_cases halt : MsgAltX X cfg s' msg a
  · exact Or.inr halt
  left
  have hstep := fun fresh => (step_sim cfg fresh hs hh).2 a
  cases s <;> cases s' <;> simp only [SessSimX] at hs
  case connected.connected e e' =>
    subst hs; exact hr
  all_goals
    intro fresh
    exact ((hstep fresh) (hr fresh)).resolve_right halt

/-- A HelloRetryRequest that the TLS 1.3 client reads in the first `WAIT_SH`. -/
def EscReads {K : Type} (cfg : ClientConfig K) (c : Connection) : Prop :=
  ∃ c2 msg rest h, Reads cfg c c2 ∧ c2.pending = msg ++ rest ∧ IsMessage msg ∧
    c2.session = .waitSh h ∧ h.retry = none ∧ isHelloRetryRequest msg = true

theorem reads_sim {K : Type} {cfg : ClientConfig K} {c c1 c' : Connection}
    (hr : Reads cfg c c1) (hc : ConnSimX X c c') :
    (∃ c1', Reads cfg c' c1' ∧ ConnSimX X c1 c1') ∨ EscReads cfg c := by
  induction hr with
  | refl => exact Or.inl ⟨c', .refl _, hc⟩
  | @message c1 s' msg rest hc1 hp hm hs hre ih =>
    rcases ih with ⟨c1', hr1, hsim⟩ | he
    · by_cases hx : ∃ h, c1.session = .waitSh h ∧ h.retry = none ∧ isHelloRetryRequest msg = true
      · obtain ⟨h, h1, h2, h3⟩ := hx
        exact Or.inr ⟨c1, msg, rest, h, hc1, hp, hm, h1, h2, h3⟩
      · have hh : NoHrr c1.session msg := by
          intro h h1 h2
          cases hb : isHelloRetryRequest msg
          · rfl
          · exact absurd ⟨h, h1, h2, hb⟩ hx
        obtain ⟨s1', ht', hs1⟩ := takes_sim hsim.session hs hh
        refine Or.inl ⟨_, .message hr1 (by rw [hsim.pending]; exact hp) hm ht' hre, ?_⟩
        exact ⟨hs1, by simp [hsim.seq], rfl, hsim.received, hsim.closed⟩
    · exact Or.inr he

theorem sim_fed {c c' : Connection} (hc : ConnSimX X c c') (x : ByteArray) :
    ConnSimX X { c with seq := c.seq + 1, pending := c.pending ++ x }
      { c' with seq := c'.seq + 1, pending := c'.pending ++ x } :=
  ⟨hc.session, by simp [hc.seq], by simp [hc.pending], hc.received, hc.closed⟩

/-- A HelloRetryRequest in the first `WAIT_SH`, in the record `r` after the client `c`. -/
def EscRec {K : Type} (cfg : ClientConfig K) (c : Connection) (r : Record) : Prop :=
  ∃ x, r.type ≠ ContentType.changeCipherSpec.code ∧ c.openRecord r = .ok (.handshake, x) ∧
    EscReads cfg { c with seq := c.seq + 1, pending := c.pending ++ x }

theorem receives_sim {K : Type} {cfg : ClientConfig K} {c c1 c' : Connection} {r : Record}
    (hr : Receives cfg c r c1) (hc : ConnSimX X c c') :
    (∃ c1', Receives cfg c' r c1' ∧ ConnSimX X c1 c1') ∨ EscRec cfg c r := by
  have hh := sim_handshaking hc.session
  cases hr with
  | changeCipherSpec ht h hp =>
    exact Or.inl ⟨c', .changeCipherSpec ht (by rw [hh]; exact h) (by rw [hc.pending]; exact hp), hc⟩
  | handshake ht ho h hp =>
    rcases reads_sim h (sim_fed hc _) with ⟨c1', h1, h2⟩ | he
    · exact Or.inl ⟨c1', .handshake ht (by rw [sim_open hc]; exact ho) h1
        (by rw [h2.pending]; exact hp), h2⟩
    · exact Or.inr ⟨_, ht, ho, he⟩
  | userCanceled ht ho hp hx hd =>
    exact Or.inl ⟨_, .userCanceled ht (by rw [sim_open hc]; exact ho) (by rw [hc.pending]; exact hp)
      hx hd, ⟨hc.session, by simp [hc.seq], hc.pending, hc.received, hc.closed⟩⟩
  | closeNotify ht ho hp hx hd hs =>
    exact Or.inl ⟨_, .closeNotify ht (by rw [sim_open hc]; exact ho) (by rw [hc.pending]; exact hp)
      hx hd (by rw [hh]; exact hs), ⟨hc.session, by simp [hc.seq], hc.pending, hc.received, rfl⟩⟩
  | applicationData ht ho hp hs =>
    exact Or.inl ⟨_, .applicationData ht (by rw [sim_open hc]; exact ho)
      (by rw [hc.pending]; exact hp) (by rw [hh]; exact hs),
      ⟨hc.session, by simp [hc.seq], hc.pending, by simp [hc.received], hc.closed⟩⟩

/-- A message that a named alternative refuses, in the record `r` after the dual client `c'`. -/
def AltRecX (X : Nat → Prop) {K : Type} (cfg : ClientConfig K) (c' : Connection) (r : Record)
    (a : AlertDescription) : Prop :=
  ∃ x msg rest c1', r.type ≠ ContentType.changeCipherSpec.code ∧
    c'.openRecord r = .ok (.handshake, x) ∧
    Reads cfg { c' with seq := c'.seq + 1, pending := c'.pending ++ x } c1' ∧
    c1'.pending = msg ++ rest ∧ IsMessage msg ∧ MsgAltX X cfg c1'.session msg a

theorem refuses_sim {K : Type} {cfg : ClientConfig K} {c c' : Connection} {r : Record}
    {s : Session} {a : AlertDescription} (hr : Refuses cfg c r s a) (hc : ConnSimX X c c') :
    (∃ s', Refuses cfg c' r s' a) ∨ EscRec cfg c r ∨ AltRecX X cfg c' r a := by
  have hh := sim_handshaking hc.session
  cases hr with
  | changeCipherSpec ht h => exact Or.inl ⟨_, .changeCipherSpec ht (by rw [hh]; exact h)⟩
  | interleavedChange ht hp =>
    exact Or.inl ⟨_, .interleavedChange ht (by rw [hc.pending]; exact hp)⟩
  | record ht ho => exact Or.inl ⟨_, .record ht (by rw [sim_open hc]; exact ho)⟩
  | protectedChange ht ho => exact Or.inl ⟨_, .protectedChange ht (by rw [sim_open hc]; exact ho)⟩
  | @message x msg rest c1 a ht ho h hp hm hrm =>
    rcases reads_sim h (sim_fed hc _) with ⟨c1', h1, h2⟩ | he
    · by_cases hx : ∃ h, c1.session = .waitSh h ∧ h.retry = none ∧ isHelloRetryRequest msg = true
      · obtain ⟨h0, k1, k2, k3⟩ := hx
        exact Or.inr (Or.inl ⟨x, ht, ho, c1, msg, rest, h0, h, hp, hm, k1, k2, k3⟩)
      · have hn : NoHrr c1.session msg := by
          intro h0 k1 k2
          cases hb : isHelloRetryRequest msg
          · rfl
          · exact absurd ⟨h0, k1, k2, hb⟩ hx
        rcases refuses_msg_sim h2.session hrm hn with k | k
        · exact Or.inl ⟨_, .message ht (by rw [sim_open hc]; exact ho) h1
            (by rw [h2.pending]; exact hp) hm k⟩
        · exact Or.inr (Or.inr ⟨x, msg, rest, c1', ht, by rw [sim_open hc]; exact ho, h1,
            by rw [h2.pending]; exact hp, hm, k⟩)
    · exact Or.inr (Or.inl ⟨x, ht, ho, he⟩)
  | @boundary x msg rest c1 ht ho h hp hm he hre =>
    rcases reads_sim h (sim_fed hc _) with ⟨c1', h1, h2⟩ | he'
    · exact Or.inl ⟨_, .boundary ht (by rw [sim_open hc]; exact ho) h1
        (by rw [h2.pending]; exact hp) hm he hre⟩
    · exact Or.inr (Or.inl ⟨x, ht, ho, he'⟩)
  | interleaved ht ho hx hp =>
    exact Or.inl ⟨_, .interleaved ht (by rw [sim_open hc]; exact ho) hx (by rw [hc.pending]; exact hp)⟩
  | alert ht ho hx => exact Or.inl ⟨_, .alert ht (by rw [sim_open hc]; exact ho) hx⟩
  | applicationData ht ho hs =>
    exact Or.inl ⟨_, .applicationData ht (by rw [sim_open hc]; exact ho) (by rw [hh]; exact hs)⟩

/-- A HelloRetryRequest that the TLS 1.3 client reads in the first `WAIT_SH`, in a record of the
octets `b`. -/
def EscRun {K : Type} (cfg : ClientConfig K) (h : Hello) (b : ByteArray) : Prop :=
  ∃ b0 c0 r y, Run cfg h b0 c0 ∧ c0.closed = false ∧ EscRec cfg c0 r ∧
    b = b0 ++ encodeRecord r.type r.version r.fragment ++ y

theorem esc_more {K : Type} {cfg : ClientConfig K} {h : Hello} {b : ByteArray} (he : EscRun cfg h b)
    (z : ByteArray) : EscRun cfg h (b ++ z) := by
  obtain ⟨b0, c0, r, y, k1, k2, k3, rfl⟩ := he
  exact ⟨b0, c0, r, y ++ z, k1, k2, k3, by simp only [ByteArray.append_assoc]⟩

/-- The TLS 1.3 client's runs are the dual client's, but for a HelloRetryRequest in the first
`WAIT_SH`. -/
theorem run_sim {K : Type} {cfg : ClientConfig K} {h h' : Hello} (hs : HelloSimX X h h') {b : ByteArray}
    {c : Connection} (hr : Run cfg h b c) :
    (∃ c', Run cfg h' b c' ∧ ConnSimX X c c') ∨ EscRun cfg h b := by
  induction hr with
  | start => exact Or.inl ⟨_, .start, ⟨hs, rfl, rfl, rfl, rfl⟩⟩
  | @record b c c1 r hc ho hr ih =>
    rcases ih with ⟨c', h1, h2⟩ | he
    · rcases receives_sim hr h2 with ⟨c1', k1, k2⟩ | he
      · exact Or.inl ⟨c1', .record h1 (by rw [h2.closed]; exact ho) k1, k2⟩
      · exact Or.inr ⟨b, c, r, ByteArray.empty, hc, ho, he, by rw [ByteArray.append_empty]⟩
    · exact Or.inr (esc_more he _)
  | @update b c e e' hc hs' hu ih =>
    rcases ih with ⟨c', h1, h2⟩ | he
    · have hs2 := h2.session
      rw [hs'] at hs2
      cases hc' : c'.session <;> rw [hc'] at hs2 <;> simp only [SessSimX] at hs2
      subst hs2
      exact Or.inl ⟨_, .update h1 hc' hu, ⟨by simp [SessSimX], h2.seq, h2.pending, h2.received,
        h2.closed⟩⟩
    · exact Or.inr he
  | @ignored b c hc ho x ih =>
    rcases ih with ⟨c', h1, h2⟩ | he
    · exact Or.inl ⟨c', .ignored h1 (by rw [h2.closed]; exact ho) x, h2⟩
    · exact Or.inr (esc_more he _)

/-- A named alternative in the last record of the octets `b`. -/
def AltRunX (X : Nat → Prop) {K : Type} (cfg : ClientConfig K) (h' : Hello) (b : ByteArray) (a : AlertDescription) :
    Prop :=
  ∃ b0 c' r, Run cfg h' b0 c' ∧ c'.closed = false ∧ AltRecX X cfg c' r a ∧
    b = b0 ++ encodeRecord r.type r.version r.fragment

theorem rejects_sim {K : Type} {cfg : ClientConfig K} {h h' : Hello} (hs : HelloSimX X h h')
    {b : ByteArray} {s : Session} {a : AlertDescription} (hr : Rejects cfg h b s a) :
    (∃ s', Rejects cfg h' b s' a) ∨ EscRun cfg h b ∨ AltRunX X cfg h' b a := by
  cases hr with
  | @record b c r s a hc ho hr =>
    rcases run_sim hs hc with ⟨c', h1, h2⟩ | he
    · rcases refuses_sim hr h2 with ⟨s', k⟩ | k | k
      · exact Or.inl ⟨s', .record h1 (by rw [h2.closed]; exact ho) k⟩
      · exact Or.inr (Or.inl ⟨b, c, r, ByteArray.empty, hc, ho, k, by rw [ByteArray.append_empty]⟩)
      · exact Or.inr (Or.inr ⟨b, c', r, h1, by rw [h2.closed]; exact ho, k, rfl⟩)
    · exact Or.inr (Or.inl (esc_more he _))
  | @overflow b c type version length hc ho hl =>
    rcases run_sim hs hc with ⟨c', h1, h2⟩ | he
    · exact Or.inl ⟨_, .overflow h1 (by rw [h2.closed]; exact ho) hl⟩
    · exact Or.inr (Or.inl (esc_more he _))

theorem ends_sim {K : Type} {cfg : ClientConfig K} {h h' : Hello} (hs : HelloSimX X h h')
    {b : ByteArray} {d : Nat} (hr : Ends cfg h b d) : Ends cfg h' b d ∨ EscRun cfg h b := by
  cases hr with
  | @record b c r d hc ho he =>
    rcases run_sim hs hc with ⟨c', h1, h2⟩ | he'
    · cases he with
      | alert ht ho' hp hx hu hcn =>
        have hh := sim_handshaking h2.session
        exact Or.inl (.record h1 (by rw [h2.closed]; exact ho)
          (.alert ht (by rw [sim_open h2]; exact ho') (by rw [h2.pending]; exact hp) hx hu
            (by rw [hh]; exact hcn)))
    · exact Or.inr (esc_more he' _)

/-! ## The dual client's alternatives -/

/-- The extension types only the dual offer has: `ec_point_formats` (11) and
`extended_master_secret` (23). -/
abbrev D12 (t : Nat) : Prop := t = 11 ∨ t = 23

abbrev OfferSim := OfferSimX D12
abbrev Ext12 := ExtX D12
abbrev CertExt12 := CertExtX D12
abbrev NegSim := NegSimX D12
abbrev HelloSim := HelloSimX D12
abbrev SessSim := SessSimX D12

attribute [simp] SessSimX
abbrev ExtMsg := ExtMsgX D12
abbrev MsgAlt {K : Type} := @MsgAltX D12 K
abbrev ConnSim := ConnSimX D12
abbrev AltRec {K : Type} := @AltRecX D12 K
abbrev AltRun {K : Type} := @AltRunX D12 K

theorem OfferSim.refl (o : Offer) : OfferSim o o := OfferSimX.refl D12 o

end TlsClient.DualP
