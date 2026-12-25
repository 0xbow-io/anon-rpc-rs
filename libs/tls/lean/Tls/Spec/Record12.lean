import Tls.Spec.Record

/-!
# The TLS 1.2 record layer under the AEAD cipher suites (RFC 5246 sections 6 and 7.1, RFC 5288, RFC 7905)

RFC 5246 section 6.2.3.3's `GenericAEADCipher` fragment for the two AES-GCM suites of RFC 5288 and
the ChaCha20-Poly1305 suites of RFC 7905, the sequence numbers of section 6.1, the additional data
of section 6.2.3.3, and the ChangeCipherSpec message of section 7.1. The AEAD algorithms are
`aead_lean`'s RFC 5116 algorithms; this module adds the nonces, the fragment's layout, the
receiver's checks and the alert each failure raises.
-/

namespace Tls.Spec.Tls12

/-- The record protection of the AEAD cipher suites: AEAD_AES_128_GCM and AEAD_AES_256_GCM under
RFC 5288, AEAD_CHACHA20_POLY1305 under RFC 7905. -/
inductive RecordAead where
  | aes128Gcm
  | aes256Gcm
  | chaCha20Poly1305
  deriving DecidableEq, Repr

namespace RecordAead

/-- The RFC 5116 algorithm (RFC 5288 section 3, RFC 7905 section 2). -/
def aead : RecordAead → Aead.Spec.Rfc5116.Algorithm
  | .aes128Gcm => Aead.Spec.Rfc5116.aes128Gcm
  | .aes256Gcm => Aead.Spec.Rfc5116.aes256Gcm
  | .chaCha20Poly1305 => Aead.Spec.Rfc5116.chacha20Poly1305

/-- RFC 5246 section 6.3's `SecurityParameters.fixed_iv_length`, the octets of `client_write_IV`
and `server_write_IV`: RFC 5288 section 3, "The salt is the "implicit" part of the nonce ... the
`fixed_iv_length` is 4 octets"; RFC 7905 section 2, "The `fixed_iv_length` is 12 octets". -/
def fixedIvLength : RecordAead → Nat
  | .chaCha20Poly1305 => 12
  | _ => 4

/-- RFC 5246 section 6.2.3.3's `SecurityParameters.record_iv_length`, the explicit nonce each
record carries: RFC 5288 section 3, "`record_iv_length` is 8"; RFC 7905 section 2, "The
`record_iv_length` is 0". -/
def recordIvLength : RecordAead → Nat
  | .chaCha20Poly1305 => 0
  | _ => 8

end RecordAead

/-- RFC 5246 section 6.1's sequence numbers "are of type uint64 and may not exceed 2^64-1". -/
def maxSequenceNumber12 : Nat := 2 ^ 64 - 1

/-- RFC 5246 section 6.2.3.3:

```
additional_data = seq_num + TLSCompressed.type +
                  TLSCompressed.version + TLSCompressed.length;
```

"where "+" denotes concatenation", `seq_num` a uint64 and the length the plaintext's (no
compression: `TLSCompressed` is `TLSPlaintext`). -/
def additionalData (seq type version length : Nat) : ByteArray :=
  uintBytes 8 seq ++ u8 type ++ u16 version ++ u16 length

/-- The nonce of the record numbered `seq` whose explicit nonce is `explicit`, under the fixed IV
`iv`.

RFC 5288 section 3:

```
struct {
   opaque salt[4];
   opaque nonce_explicit[8];
} GCMNonce;
```

"The salt is the "implicit" part of the nonce and is not sent in the packet. Instead, the salt is
generated as part of the handshake process: it is either the client_write_IV ... or the
server_write_IV". RFC 7905 section 2: "The 64-bit record sequence number is serialized as an 8-byte,
big-endian value and padded on the left with four 0x00 bytes. The padded sequence number is XORed
with the client_write_IV ... or server_write_IV", RFC 8446 section 5.3's construction. -/
def recordNonce (a : RecordAead) (iv : ByteArray) (seq : Nat) (explicit : ByteArray) : ByteArray :=
  match a with
  | .chaCha20Poly1305 => Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq)
  | _ => iv ++ explicit

/-- The sender's `nonce_explicit` for the record numbered `seq`, from the eight octets `base` it
cut from the key block: `base` exclusive-ored with `seq_num`. RFC 5288 section 3: "Each value of
the nonce_explicit MUST be distinct for each distinct invocation of the GCM encrypt function for any
fixed key", which `explicitNonce_injective` gives. -/
def explicitNonce (base : ByteArray) (seq : Nat) : ByteArray :=
  Aead.Spec.xorBytes base (uintBytes 8 seq)

/-- RFC 5246 section 6.2.3.3's protection of a record of type `type` with plaintext `content`
under `key`, the fixed IV `iv` and the sequence number `seq`, with the explicit nonce `explicit`:
the `TLSCiphertext` octets, the header (section 6.2.1: type, `ProtocolVersion` 3,3 and the
length) then `record_iv_length` octets of `nonce_explicit` and `aead_output = AEADEncrypt(
write_key, nonce, plaintext, additional_data)`. `none` when the sequence number would exceed
section 6.1's limit, the plaintext exceeds section 6.2.1's "The length MUST NOT exceed 2^14", the
IV or explicit nonce has the wrong length, or the AEAD refuses. -/
def protectRecord12 (a : RecordAead) (key iv : ByteArray) (seq : Nat) (explicit : ByteArray)
    (type : ContentType) (content : ByteArray) : Option ByteArray :=
  if maxSequenceNumber12 < seq ∨ maxPlaintextLength < content.size ∨
      iv.size ≠ a.fixedIvLength ∨ explicit.size ≠ a.recordIvLength then none
  else do
    let c ← a.aead.encrypt key (recordNonce a iv seq explicit)
      (additionalData seq type.code 0x0303 content.size) content
    pure (encodeRecord type.code 0x0303 (explicit ++ c))

/-- RFC 5246 section 6.2.1's `ContentType`: change_cipher_spec(20), alert(21), handshake(22),
application_data(23). -/
def contentType? (c : Nat) : Option ContentType :=
  [ContentType.changeCipherSpec, .alert, .handshake, .applicationData].find? (·.code = c)

/-- The receiver's deprotection of a `TLSCiphertext` `r` under `key`, the fixed IV `iv` and the
sequence number `seq`. In order:
- a type section 6.2.1 does not define is `unexpected_message` (section 6: "If a TLS
  implementation receives an unexpected record type, it MUST send an unexpected_message alert");
- a fragment shorter than `record_iv_length` plus the tag cannot be a `GenericAEADCipher`, and
  cannot authenticate: `bad_record_mac`;
- a plaintext over 2^14 octets is `record_overflow` (section 6.2.1, "The length MUST NOT exceed
  2^14"; section 7.2.2's `record_overflow`); an AEAD fragment's plaintext length is its length
  less `record_iv_length` and the tag, known before decryption;
- a sequence number past section 6.1's limit has no key to open under: `bad_record_mac`;
- then `AEADDecrypt(read_key, nonce, aead_output, additional_data)`, "If the decryption fails, a
  fatal bad_record_mac alert MUST be generated" (section 6.2.3.3), the additional data carrying
  the received type and version.

The plaintext and its type on success. -/
def deprotectRecord12 (a : RecordAead) (key iv : ByteArray) (seq : Nat) (r : Record) :
    Except AlertDescription (ContentType × ByteArray) := do
  let some t := contentType? r.type | throw .unexpectedMessage
  let ex := a.recordIvLength
  if r.fragment.size < ex + a.aead.tagLen then throw .badRecordMac
  let length := r.fragment.size - ex - a.aead.tagLen
  if maxPlaintextLength < length then throw .recordOverflow
  if maxSequenceNumber12 < seq ∨ iv.size ≠ a.fixedIvLength then throw .badRecordMac
  let explicit := r.fragment.extract 0 ex
  let some content := a.aead.decrypt key (recordNonce a iv seq explicit)
      (additionalData seq r.type r.version length) (r.fragment.extract ex r.fragment.size)
    | throw .badRecordMac
  pure (t, content)

/-- A record in the clear, `TLSPlaintext` (section 6.2.1): its type, which must be one section
6.2.1 defines ("If a TLS implementation receives an unexpected record type, it MUST send an
unexpected_message alert", section 6), and its fragment, of which "The length MUST NOT exceed
2^14" (section 6.2.1; section 7.2.2's `record_overflow`). -/
def plainRecord12 (r : Record) : Except AlertDescription (ContentType × ByteArray) :=
  match contentType? r.type with
  | some t => if maxPlaintextLength < r.fragment.size then throw .recordOverflow
    else pure (t, r.fragment)
  | none => throw .unexpectedMessage

/-- The client's reading of a received record `r` under its read state: `keys` is `none` until
the server's ChangeCipherSpec, the current read state of section 6.1 that "specifies no
encryption", and afterwards the AEAD, key, fixed IV and sequence number of the pending state made
current. Section 7.1: after a ChangeCipherSpec "subsequent records will be protected under the
newly negotiated CipherSpec and keys", so under the read keys every record is deprotected, a
ChangeCipherSpec record too. -/
def openRecord12 (keys : Option (RecordAead × ByteArray × ByteArray × Nat)) (r : Record) :
    Except AlertDescription (ContentType × ByteArray) :=
  match keys with
  | none => plainRecord12 r
  | some (a, key, iv, seq) => deprotectRecord12 a key iv seq r

/-- RFC 5246 section 6.2.3: a `TLSCiphertext`'s length "MUST NOT exceed 2^14 + 2048", and section
7.2.2's `record_overflow` is "A TLSCiphertext record was received that had a length more than
2^14+2048 bytes". The client can tell from the header. -/
def maxCiphertextLength12 : Nat := 2 ^ 14 + 2048

/-- RFC 5246 section 7.1: "The ChangeCipherSpec message is sent by both the client and the server
to notify the receiving party that subsequent records will be protected under the newly negotiated
CipherSpec and keys", `struct { enum { change_cipher_spec(1), (255) } type; } ChangeCipherSpec;`,
one octet of value 1; section 7.4's handshake order puts the server's after the client's Finished
and before the server's. `waiting` says the client is at that point and `pending` that a
handshake message is partly received: a key change between the fragments of one message would put
them under two keys (RFC 8446 section 5.1 makes this `unexpected_message`). Anything else is
`unexpected_message`. -/
def onChangeCipherSpec (waiting pending : Bool) (fragment : ByteArray) :
    Except AlertDescription Unit :=
  if waiting ∧ ¬ pending ∧ bytesEq fragment (u8 1) then pure () else throw .unexpectedMessage

/-! ## Distinct explicit nonces -/

theorem uintBytes_size (w x : Nat) : (uintBytes w x).size = w := by
  simp [uintBytes, ByteArray.size]

theorem uintBytes_eight (x : Nat) : (uintBytes 8 x).data.toList =
    [UInt8.ofNat (x / 256 ^ 7), UInt8.ofNat (x / 256 ^ 6), UInt8.ofNat (x / 256 ^ 5),
      UInt8.ofNat (x / 256 ^ 4), UInt8.ofNat (x / 256 ^ 3), UInt8.ofNat (x / 256 ^ 2),
      UInt8.ofNat (x / 256 ^ 1), UInt8.ofNat (x / 256 ^ 0)] := by
  simp [uintBytes, List.range_succ]

theorem ofNat_eq (a b : Nat) (h : UInt8.ofNat a = UInt8.ofNat b) : a % 256 = b % 256 := by
  have := congrArg UInt8.toNat h
  simpa [UInt8.toNat_ofNat'] using this

/-- Eight big-endian octets name a number below 2^64. -/
theorem uintBytes_injective (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : uintBytes 8 x = uintBytes 8 y) : x = y := by
  have e := congrArg (fun b : ByteArray => b.data.toList) h
  simp only [uintBytes_eight, List.cons.injEq, and_true] at e
  obtain ⟨e7, e6, e5, e4, e3, e2, e1, e0⟩ := e
  have d7 := ofNat_eq _ _ e7; have d6 := ofNat_eq _ _ e6; have d5 := ofNat_eq _ _ e5
  have d4 := ofNat_eq _ _ e4; have d3 := ofNat_eq _ _ e3; have d2 := ofNat_eq _ _ e2
  have d1 := ofNat_eq _ _ e1; have d0 := ofNat_eq _ _ e0
  omega

/-- RFC 5288 section 3's requirement on the sender's choice: under one key (one `base`), records
with different sequence numbers have different explicit nonces. -/
theorem explicitNonce_injective (base : ByteArray) (hb : base.size = 8) (x y : Nat)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : explicitNonce base x = explicitNonce base y) :
    x = y := by
  apply uintBytes_injective x y hx hy
  apply ByteArray.ext
  apply Array.ext
  · simp [uintBytes]
  · intro i hi _
    have hi8 : i < 8 := by simpa [uintBytes] using hi
    have hib : i < base.size := by omega
    have e := congrArg (fun b : ByteArray => b.data[i]!) h
    simp only [explicitNonce, Aead.Spec.xorBytes] at e
    rw [getElem!_pos (Array.ofFn _) i (by simp; omega),
      getElem!_pos (Array.ofFn _) i (by simp; omega)] at e
    simp only [Array.getElem_ofFn] at e
    have cancel : ∀ a b c : UInt8, a ^^^ b = a ^^^ c → b = c := by
      intro a b c hc
      have := congrArg (a ^^^ ·) hc
      simpa [← UInt8.xor_assoc] using this
    have e2 := cancel _ _ _ e
    have gx : (uintBytes 8 x).get! i = (uintBytes 8 x).data[i] := by
      simp only [ByteArray.get!]; exact getElem!_pos _ i _
    have gy : (uintBytes 8 y).get! i = (uintBytes 8 y).data[i] := by
      simp only [ByteArray.get!]; exact getElem!_pos _ i _
    rw [gx, gy] at e2
    exact e2

/-! The server's ChangeCipherSpec: accepted once, where expected, with nothing pending. -/

theorem u8_one : u8 1 = ⟨#[1]⟩ := by
  apply ByteArray.ext
  simp [u8, uintBytes]
  exact ⟨0, rfl⟩

example : onChangeCipherSpec true false ⟨#[1]⟩ = .ok () := by
  simp [onChangeCipherSpec, bytesEq, u8_one]; rfl
example : onChangeCipherSpec true true ⟨#[1]⟩ = .error .unexpectedMessage := rfl
example : onChangeCipherSpec false false ⟨#[1]⟩ = .error .unexpectedMessage := rfl
example : onChangeCipherSpec true false ⟨#[2]⟩ = .error .unexpectedMessage := by
  simp [onChangeCipherSpec, bytesEq, u8_one]; rfl
example : onChangeCipherSpec true false ⟨#[1, 1]⟩ = .error .unexpectedMessage := by
  simp [onChangeCipherSpec, bytesEq, u8_one]; rfl

/-! Records in the clear, and a protected record too short for its explicit nonce and tag. -/

example : openRecord12 none ⟨22, 0x0303, ⟨#[]⟩⟩ = .ok (.handshake, ⟨#[]⟩) := rfl
example : openRecord12 none ⟨24, 0x0303, ⟨#[]⟩⟩ = .error .unexpectedMessage := rfl
example : openRecord12 (some (.aes128Gcm, ByteArray.empty, ByteArray.empty, 0))
    ⟨20, 0x0303, ⟨#[1]⟩⟩ = .error .badRecordMac := rfl
example : openRecord12 (some (.aes128Gcm, ByteArray.empty, ByteArray.empty, 0))
    ⟨23, 0x0303, ⟨#[0]⟩⟩ = .error .badRecordMac := rfl

end Tls.Spec.Tls12
