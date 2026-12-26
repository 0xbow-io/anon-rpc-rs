import TlsClient.Proofs.Authentication
import TlsClient.Proofs.Ske12

/-!
# Server authentication by X.509 for TLS 1.2

`authentication12` is `authentication` with the signatures of RFC 5246 section 7.4.3: a
ServerKeyExchange signed with the hash and signature algorithm pair of its `SignatureScheme` code.
A trust store that meets `TrustLaw` and a provider whose signature verifier is `Sound` give
`AuthLaw12` over it, as they give `AuthLaw` for TLS 1.3.
-/

open Aeneas Aeneas.Std Result
open X509.Spec X509.Spec.Der X509Verify
open tls_client

namespace TlsClient.TrustP

open TlsClient.CodecP TlsClient.SessionP TlsClient.RecordP TlsClient.ChecksP TlsClient.MessageP

/-- A ServerKeyExchange signature under the pair a code names in TLS 1.2. RFC 5246 section
7.4.1.4.1 names a hash and a signature algorithm, so `ecdsa_secp256r1_sha256` (0x0403) is ECDSA
with SHA-256 and `ecdsa_secp384r1_sha384` (0x0503) ECDSA with SHA-384, on the curve of the key
whichever it is (RFC 8422 section 5.4); 0x0807 is Ed25519 (RFC 8422 section 3); the
`rsa_pkcs1` codes are RSASSA-PKCS1-v1_5 and the `rsa_pss_rsae` codes RSASSA-PSS (RFC 8446
section 4.2.3, which defines both for TLS 1.2), each with its hash, under an `rsaEncryption` key.
No other pair has a valid signature. -/
def signatureValid12 (key : PublicKey) (code : Nat) (content signature : Bytes) : Bool :=
  match key, code with
  | .ec .p256 k, 0x0403 => ecdsaValid .p256 sha256 k content signature
  | .ec .p384 k, 0x0403 => ecdsaValid .p384 sha256 k content signature
  | .ec .p256 k, 0x0503 => ecdsaValid .p256 sha384 k content signature
  | .ec .p384 k, 0x0503 => ecdsaValid .p384 sha384 k content signature
  | .ed25519 k, 0x0807 => Ecc.Spec.Ed25519.verify sha512 k content signature
  | .rsa .rsaEncryption k, 0x0401 => rsaVerifies (.pkcs1v15 .sha256) k content signature
  | .rsa .rsaEncryption k, 0x0501 => rsaVerifies (.pkcs1v15 .sha384) k content signature
  | .rsa .rsaEncryption k, 0x0601 => rsaVerifies (.pkcs1v15 .sha512) k content signature
  | .rsa .rsaEncryption k, 0x0804 => rsaVerifies (pssScheme .sha256) k content signature
  | .rsa .rsaEncryption k, 0x0805 => rsaVerifies (pssScheme .sha384) k content signature
  | .rsa .rsaEncryption k, 0x0806 => rsaVerifies (pssScheme .sha512) k content signature
  | _, _ => false

/-- Server authentication by X.509 at `time`, for the server `ref`, with TLS 1.2's signatures. -/
def authentication12 (answer : Answer) (time : DateTime) (ref : ReferenceId) :
    Tls.Spec.Authentication PublicKey where
  authenticate := (authentication answer time ref).authenticate
  kind := kindOf
  verify key code content signature :=
    signatureValid12 key code (ofByteArray content) (ofByteArray signature)

/-- **The client's `AuthLaw12`, from its trust store and its provider's signature verifier.** -/
theorem auth_law12 {P T H K E D : Type} {inst : provider.Provider P H K E D}
    {tinst : verify.ServerVerifier T} {env : handshake.Env P T} {answer : Answer}
    (ht : TrustLaw tinst env.config.verifier answer)
    (hs : Sound inst.x509_verifysignatureVerifierInst env.p) :
    Ske12P.AuthLaw12 inst (verify.Authenticator.Blanket inst tinst) env
      (authentication12 answer (dateTime env.config.time) (refOfServer env.server)) KeyRel where
  kind := (auth_law ht hs).kind
  chain := (auth_law ht hs).chain
  verify := by
    intro key key' code scheme content signature hrel hscheme hcl hsl o ho
    show _ ⦃ b => b = signatureValid12 key' code.val (ofByteArray (bs content.val))
      (ofByteArray (bs signature.val)) ⦄
    rw [bytes_bs, bytes_bs]
    have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have hfit : KeyFor scheme (bytes o.val) ∧ ∀ m sig,
        schemeValid scheme (bytes o.val) m sig = signatureValid12 key' code.val m sig := by
      have ho : keyOctets key = o := by
        cases key <;> simpa [x509_verify.signature.PublicKey.octets, keyOctets] using ho
      subst ho
      unfold tls12.server_key_exchange_scheme at hscheme
      split at hscheme
      case h_10 => simp at hscheme
      all_goals
        rcases key with ⟨_ | _, k⟩ | k | ⟨_ | _, k⟩ | ⟨_ | _ | _, k⟩ <;>
          simp only [Result.ok.injEq, Option.some.injEq, reduceCtorEq] at hscheme
      all_goals
        subst hscheme
        cases key' <;> simp only [KeyRel] at hrel
      all_goals
        first
        | (obtain ⟨rfl, rfl, h1, h2⟩ := hrel; exact ⟨⟨h1, h2⟩, fun _ _ => rfl⟩)
        | (obtain ⟨rfl, rfl, h1⟩ := hrel; exact ⟨h1, fun _ _ => rfl⟩)
        | (obtain ⟨rfl, h1⟩ := hrel; exact ⟨h1, fun _ _ => rfl⟩)
        | (obtain ⟨rfl, -, h1, h2⟩ := hrel
           refine ⟨⟨_, h1, h2⟩, fun _ _ => ?_⟩
           simp only [schemeValid, rsaValid, keyOctets, h1]
           rfl)
    refine WP.spec_mono (hs scheme o content signature hfit.1 (by omega)) ?_
    intro b hb
    rw [hb, hfit.2]

end TlsClient.TrustP
