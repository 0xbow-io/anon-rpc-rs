/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- The primitives come from their crates' own extractions under the same names. Where the other
  extraction evaluates a constant, or names a method differently, the definition below passes it on.
- ct-wipe's `Wipe` writes `T::default()` over a `Plain` value (`src/wipe.rs`) and over each element
  of an array.
- `core` functions are Rust's documented behaviour.
- tls-client's `prf::prf` and the `PrfProvider` trait's default `prf` are tls-client's own
  extraction's, which the floor's `PrfProvider` calls.
-/
module
public import Aeneas
public import TlsClientFloor.Types
public import AesGcm.Funs
public import Chacha20Poly1305.Funs
public import EccP256.Funs
public import EccP384.Funs
public import X25519.Funs
public import Ed25519.Funs
public import MlDsaVerify.Funs
public import RsaVerify.Funs
public import Sha2Hmac.Funs
public import TlsClient.Funs
public import X509Verify.Funs
public import MlKemCrate.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace tls_client_floor

/-! ### core -/

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | none => ok (.Break none)
  | some x => ok (.Continue x)

@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _) :
    Option Never → Result (Option T)
  | _ => ok none

@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T : Type _} {E : Type _} :
    _root_.Aeneas.Std.core.result.Result T E → Result (Option T)
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

/-! ### ct-wipe -/

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Array.make N l h) else fail .panic

/-! ### Methods named after a field, which their extractions call `impl.point` -/

@[rust_fun "ecc_p256::keys::{ecc_p256::keys::PublicKey}::point"]
def ecc_p256.keys.PublicKey.point : _root_.ecc_p256.keys.PublicKey →
    Result _root_.ecc_p256.sec1.AffinePoint := _root_.ecc_p256.keys.PublicKey.impl.point

@[rust_fun "ecc_p384::ecdh::{ecc_p384::ecdh::PublicKey}::point"]
def ecc_p384.ecdh.PublicKey.point : _root_.ecc_p384.ecdh.PublicKey →
    Result _root_.ecc_p384.sec1.AffinePoint := _root_.ecc_p384.ecdh.PublicKey.impl.point

/-! ### Constants -/

@[rust_const "rsa_verify::tls::RSA_PSS_RSAE_SHA256"]
def rsa_verify.tls.RSA_PSS_RSAE_SHA256 : Result _root_.rsa_verify.tls.PssScheme :=
  ok _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA256

@[rust_const "rsa_verify::tls::RSA_PSS_RSAE_SHA384"]
def rsa_verify.tls.RSA_PSS_RSAE_SHA384 : Result _root_.rsa_verify.tls.PssScheme :=
  ok _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA384

@[rust_const "rsa_verify::tls::RSA_PSS_RSAE_SHA512"]
def rsa_verify.tls.RSA_PSS_RSAE_SHA512 : Result _root_.rsa_verify.tls.PssScheme :=
  ok _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA512

@[rust_const "rsa_verify::tls::RSA_PKCS1_SHA256"]
def rsa_verify.tls.RSA_PKCS1_SHA256 : Result _root_.rsa_verify.tls.Pkcs1Scheme :=
  ok _root_.rsa_verify.tls.RSA_PKCS1_SHA256

@[rust_const "rsa_verify::tls::RSA_PKCS1_SHA384"]
def rsa_verify.tls.RSA_PKCS1_SHA384 : Result _root_.rsa_verify.tls.Pkcs1Scheme :=
  ok _root_.rsa_verify.tls.RSA_PKCS1_SHA384

@[rust_const "rsa_verify::tls::RSA_PKCS1_SHA512"]
def rsa_verify.tls.RSA_PKCS1_SHA512 : Result _root_.rsa_verify.tls.Pkcs1Scheme :=
  ok _root_.rsa_verify.tls.RSA_PKCS1_SHA512

@[trait_default, rust_fun "tls_client::prf::PrfProvider::prf"]
def tls_client.prf.PrfProvider.prf.default {Self Hash RecordKey Ecdh Kem : Type _}
    (inst : _root_.tls_client.prf.PrfProvider Self Hash RecordKey Ecdh Kem) :
    Self → _root_.tls_client.suite.HashAlg → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Slice Std.U8 →
      Result ((core.result.Result Unit _root_.tls_client.prf.PrfError) × (Slice Std.U8)) :=
  _root_.tls_client.prf.PrfProvider.prf.default inst

@[rust_fun "tls_client::prf::prf"]
def tls_client.prf.prf {P Hash RecordKey Ecdh Kem : Type _}
    (inst : _root_.tls_client.provider.Provider P Hash RecordKey Ecdh Kem) :
    P → _root_.tls_client.suite.HashAlg → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Slice Std.U8 →
      Result ((core.result.Result Unit _root_.tls_client.prf.PrfError) × (Slice Std.U8)) :=
  _root_.tls_client.prf.prf inst

@[rust_fun "tls_client::schedule::ct_equal"]
def tls_client.schedule.ct_equal (a b : Slice Std.U8) : Result Bool :=
  _root_.tls_client.schedule.ct_equal a b

/-- `TAG_LEN` is 16 octets (RFC 9846 section 5.2 over RFC 5116's AES-GCM and RFC 8439). -/
@[rust_const "tls_client::suite::TAG_LEN"]
def tls_client.suite.TAG_LEN : Result Std.Usize := ok 16#usize

/-- The tag of a SEQUENCE. -/
@[rust_const "x509_verify::der::SEQUENCE"]
def x509_verify.der.SEQUENCE : Result _root_.x509_verify.der.Tag :=
  ok _root_.x509_verify.der.SEQUENCE

end tls_client_floor
