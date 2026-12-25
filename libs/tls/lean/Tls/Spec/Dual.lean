import Tls.Spec.Connection
import Tls.Spec.Stream12

/-!
# The client that offers TLS 1.3 and TLS 1.2 (RFC 8446 section 4.2.1 and appendix D)

The client sends one ClientHello that offers both versions, and the server's first ServerHello
chooses between them. Section 4.2.1: "If this extension is present in the ServerHello, clients
MUST ignore the ServerHello.legacy_version value and MUST use only the "supported_versions"
extension to determine the selected version". A ServerHello without it negotiates by its
`legacy_version`, which is TLS 1.2 or a version the TLS 1.2 client refuses (appendix D.1). A
HelloRetryRequest is a TLS 1.3 message (section 4.1.4), so it chooses TLS 1.3.

After the choice, the chosen version's client reads the server's octets from the first: `Run`
with TLS 1.3's `Hello`, or `Run12` with TLS 1.2's `Config12`. Until the first handshake message
is whole, nothing is chosen, and the octets are read as TLS 1.3, the highest version offered.
Section 4.1.3's downgrade sentinels refuse a TLS 1.2 ServerHello that carries one
(`sentinel_refused`). After a HelloRetryRequest the client refuses a TLS 1.2 ServerHello
(`retry_then_tls12_refused`).
-/

namespace Tls.Spec.Dual

open Decoder

/-- The handshake octets of the plaintext records at the front of `b`: each record is a type, a
version, a `uint16` length and that many octets (RFC 8446 section 5.1, RFC 5246 section 6.2.1).
The octets end at the first record that isn't whole, at a length over `2^14`, which no plaintext
record has, and at a type that isn't `handshake`, `alert` or `change_cipher_spec`, the only ones
before the ServerHello. `fuel` bounds the records. -/
def handshakeOctets : Nat → ByteArray → ByteArray
  | 0, _ => ByteArray.empty
  | n + 1, b =>
    let len := b[3]!.toNat * 256 + b[4]!.toNat
    let t := b[0]!.toNat
    if 5 ≤ b.size ∧ 5 + len ≤ b.size ∧ len ≤ maxPlaintextLength ∧
        (t = ContentType.handshake.code ∨ t = ContentType.alert.code ∨
          t = ContentType.changeCipherSpec.code) then
      (if t = ContentType.handshake.code then b.extract 5 (5 + len) else ByteArray.empty) ++
        handshakeOctets n (b.extract (5 + len) b.size)
    else ByteArray.empty

/-- The first whole handshake message of the server's octets `b`: type, `uint24` length and that
many octets (section 4). -/
def firstMessage (b : ByteArray) : Option ByteArray :=
  let hs := handshakeOctets b.size b
  let n := 4 + (hs[1]!.toNat * 65536 + hs[2]!.toNat * 256 + hs[3]!.toNat)
  if 4 ≤ hs.size ∧ n ≤ hs.size then some (hs.extract 0 n) else none

/-- Whether an extension block, read as section 4.2's `Extension extensions<0..2^16-1>` entries
of a type and opaque data, has no "supported_versions". A malformed entry counts as one that has
it, since only TLS 1.3's reader is left to refuse it. -/
def withoutVersions : Nat → Decoder Bool
  | 0 => pure true
  | n + 1 => do
    if (← Decoder.remaining) = 0 then pure true
    else
      let t ← Decoder.u16
      let _ ← Decoder.vector 0 (2 ^ 16 - 1)
      if t = ExtensionType.supportedVersions then pure false else withoutVersions n

/-- The fields of a ServerHello body up to its extensions (section 4.1.3 and RFC 5246 section
7.4.1.3), and whether it has no "supported_versions": true when nothing follows
`legacy_compression_method`, as RFC 5246 allows. -/
def bodyWithoutVersions : Decoder Bool := do
  let _ ← Decoder.u16
  let _ ← Decoder.take 32
  let _ ← Decoder.vector 0 32
  let _ ← Decoder.u16
  let _ ← Decoder.u8
  if (← Decoder.remaining) = 0 then pure true
  else
    let block ← Decoder.vector 0 (2 ^ 16 - 1)
    pure (match StateT.run (withoutVersions block.size) ({ buf := block, pos := 0 } : Cursor) with
      | .ok (v, _) => v
      | .error _ => false)

/-- Section 4.2.1: the server's first handshake message `msg` chooses TLS 1.2 when it is a
ServerHello but not a HelloRetryRequest, and has no "supported_versions". -/
def selects12 (msg : ByteArray) : Bool :=
  msg[0]!.toNat = serverHelloType && !isHelloRetryRequest msg &&
    match StateT.run bodyWithoutVersions ({ buf := msg.extract 4 msg.size, pos := 0 } : Cursor) with
    | .ok (v, _) => v
    | .error _ => false

/-- Whether the server's octets `b` have chosen TLS 1.2. -/
def chooses12 (b : ByteArray) : Bool :=
  match firstMessage b with
  | some msg => selects12 msg
  | none => false

variable {K : Type}

/-- The client after the server's octets `b`: TLS 1.3's `c` after `Run` when they haven't chosen
TLS 1.2, else TLS 1.2's after `Run12`. -/
def Runs (cfg : ClientConfig K) (h : Hello) (cfg12 : Tls12.Config12 K) (b : ByteArray) :
    Connection ⊕ Tls12.Conn12 → Prop
  | .inl c => chooses12 b = false ∧ Run cfg h b c
  | .inr c => chooses12 b = true ∧ Tls12.Run12 cfg12 b c

/-- The client refuses the server's octets `b` with the alert `a`: the chosen version's client
does. -/
def Rejects (cfg : ClientConfig K) (h : Hello) (cfg12 : Tls12.Config12 K) (b : ByteArray)
    (a : AlertDescription) : Prop :=
  if chooses12 b then ∃ s, Tls12.Rejects12 cfg12 b s a else ∃ s, Tls.Spec.Rejects cfg h b s a

/-- The server ends the connection with an alert of code `d`. -/
def Ends (cfg : ClientConfig K) (h : Hello) (cfg12 : Tls12.Config12 K) (b : ByteArray) (d : Nat) :
    Prop :=
  if chooses12 b then Tls12.Ends12 cfg12 b d else Tls.Spec.Ends cfg h b d

/-- Before any octets, the client is TLS 1.3's in `WAIT_SH`. -/
theorem runs_start (cfg : ClientConfig K) (h : Hello) (cfg12 : Tls12.Config12 K) :
    Runs cfg h cfg12 ByteArray.empty (Sum.inl (⟨.waitSh h, 0, ByteArray.empty, ByteArray.empty, false⟩ : Connection)) :=
  ⟨by decide, .start⟩

/-! ## The downgrade sentinel and the HelloRetryRequest -/

/-- Section 4.1.3: "TLS 1.3 clients receiving a ServerHello indicating TLS 1.2 or below MUST check
that the last 8 bytes are not equal to either of these values". A TLS 1.2 ServerHello whose
random ends in a sentinel is refused, so every one the client accepts has none. -/
theorem sentinel_refused (o : Tls12.Offer) (sh : Tls12.ServerHello)
    (hs : downgradeSentinels.any (bytesEq (sh.random.extract 24 32)) = true) :
    ∀ x, Tls12.checkServerHello o sh ≠ .ok x := by
  intro x h
  have hs' : (!downgradeSentinels.any (bytesEq (sh.random.extract 24 32))) = false := by
    rw [hs]; rfl
  unfold Tls12.checkServerHello at h
  by_cases h1 : sh.serverVersion = Tls12.tls12 <;>
    simp [ensure, hs', h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h <;>
    (repeat' split at h) <;> simp_all [pure, Except.pure]

/-- The ServerHello that TLS 1.2's client accepts has no downgrade sentinel. -/
theorem accepted_no_sentinel {o : Tls12.Offer} {msg : ByteArray} {acc : Tls12.Accepted}
    (h : Tls12.onServerHello o msg = .ok acc) :
    downgradeSentinels.any (bytesEq (acc.serverRandom.extract 24 32)) = false := by
  simp only [Tls12.onServerHello, bind, Except.bind] at h
  split at h
  · simp at h
  rename_i u _
  split at h
  · simp at h
  rename_i sh hsh
  split at h
  · simp at h
  rename_i alpn halpn
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  cases hb : downgradeSentinels.any (bytesEq (sh.random.extract 24 32))
  · rfl
  · exact absurd halpn (sentinel_refused o sh hb alpn)

/-- A HelloRetryRequest chooses TLS 1.3. -/
theorem retry_chooses13 {b msg : ByteArray} (hf : firstMessage b = some msg)
    (hr : isHelloRetryRequest msg = true) : chooses12 b = false := by
  simp [chooses12, hf, selects12, hr]

/-- Section 4.2.3's common checks, for a ServerHello or a HelloRetryRequest (any `retry`), refuse
one without "supported_versions": `illegal_parameter` for a field or a sentinel, else
`protocol_version`. -/
theorem common_refused (o : Offer) (sh : ServerHello) (retry : Bool)
    (hv : ∀ v, findExtension ExtensionType.supportedVersions sh.extensions ≠
      some (.supportedVersionsServer v)) :
    ∀ x, checkServerHelloCommon o sh retry ≠ .ok x := by
  intro x h
  unfold checkServerHelloCommon at h
  split at h
  · exact hv _ (by assumption)
  · by_cases h1 : bytesEq sh.legacySessionIdEcho o.legacySessionId = true <;>
    by_cases h2 : o.cipherSuites.contains sh.cipherSuite = true <;>
    by_cases h3 : sh.legacyCompressionMethod = 0 <;>
    by_cases h4 : (!downgradeSentinels.any (bytesEq (sh.random.extract 24 32))) = true <;>
    simp [ensure, h1, h2, h3, h4, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      pure, Except.pure] at h <;>
    (repeat' split at h) <;> simp_all [pure, Except.pure]

/-- Section 4.1.4: after a HelloRetryRequest the ServerHello must be TLS 1.3's. A ServerHello
without "supported_versions" fails section 4.2.3's checks, with `illegal_parameter` for a
sentinel and `protocol_version` otherwise, so the TLS 1.3 client that the HelloRetryRequest
chose refuses a TLS 1.2 ServerHello. -/
theorem retry_then_tls12_refused (o : Offer) (r : Option RetryRequest) (sh : ServerHello)
    (hv : ∀ v, findExtension ExtensionType.supportedVersions sh.extensions ≠
      some (.supportedVersionsServer v)) :
    ∀ x, checkServerHello o r sh ≠ .ok x := by
  intro x h
  unfold checkServerHello at h
  cases hc : checkServerHelloCommon o sh false with
  | error a => simp [hc, bind, Except.bind] at h
  | ok v => exact common_refused o sh false hv v hc

/-! ## Examples -/

/-- A TLS 1.2 ServerHello: type 2, `legacy_version` 0x0303, a zero random, an empty session id,
suite 0xC02F and null compression, with no extensions. -/
def sh12 : ByteArray :=
  ⟨#[2, 0, 0, 38, 3, 3] ++ (List.replicate 32 (0 : UInt8)).toArray ++ #[0, 0xC0, 0x2F, 0]⟩

example : selects12 sh12 = true := by decide

/-- The same ServerHello in a record chooses TLS 1.2. -/
example : chooses12 (encodeRecord 22 0x0303 sh12) = true := by decide +kernel

/-- With "supported_versions" it chooses TLS 1.3. -/
example : selects12 ⟨#[2, 0, 0, 46, 3, 3] ++ (List.replicate 32 (0 : UInt8)).toArray ++
    #[0, 0xC0, 0x2F, 0, 0, 6, 0, 43, 0, 2, 3, 4]⟩ = false := by decide +kernel

/-- A partial record chooses nothing. -/
example : chooses12 ⟨#[22, 3, 3, 0, 42, 2]⟩ = false := by decide

end Tls.Spec.Dual
