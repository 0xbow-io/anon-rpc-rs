#!/usr/bin/env bash
# tls-client's Lean development: the Charon and Aeneas extraction of the client (key schedule,
# record layer, message codecs, checks, handshake and connection driver), every proof against the
# TLS 1.3 specification in libs/tls/lean, and the axiom list, through the workspace's check
# (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$REPO/lean/harness/shared-types.sh"

readonly LIB=TlsClient
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::schedule crate::record crate::codec crate::transcript crate::suite
  crate::machine crate::messages crate::checks crate::group crate::handshake crate::connection
  crate::client crate::verify crate::roots crate::cache crate::versions crate::link)
# The wipes call ct-wipe, whose volatile stores and assembly barrier stay out of the extraction:
# TlsClient/FunsExternal.lean defines each as the zeros it writes. `ct_equal` is one call of
# ct-choice's slice compare, which FunsExternal.lean writes with that crate's extraction.
# `octets` reads a borrow held in an enum through a shared borrow, which Aeneas doesn't
# translate: FunsExternal.lean defines it as the slice of either variant.
# `drop_front` is one `Vec::drain`, which Aeneas's library doesn't model, and `reserve_exact` changes
# only the capacity, which it doesn't model either.
# No extracted function calls the derived `Hash` and `Debug` impls, or the `Clone` of a `Config`.
# `LinkVerifier` records the leaf's digest in a `Cell` through a shared borrow, which Aeneas's pure
# model can't carry, so `link::verify` stays out; `link::leaf::leaf_key`, which does the rest of its
# work, is extracted.
readonly CHARON_ARGS=(--opaque ct_wipe
  --opaque tls_client::schedule::ct_equal
  --opaque tls_client::connection::drop_front --opaque tls_client::roots::octets
  --exclude '{impl core::clone::Clone for tls_client::client::Config}'
  --exclude tls_client::link::verify
  --exclude '{impl core::hash::Hash for _}' --exclude '{impl core::fmt::Debug for _}')
# TlsClient/TypesExternal.lean takes `MtcCa` from x509-verify's own extraction and defines `Arc`.
# `Guard` is the aarch64 DIT guard that ecc-field picks on this host; it is opaque.
readonly EXTERNAL_TYPES=(alloc.sync.Arc ecc_field.dit.dit_state.Guard x509_verify.mtc.MtcCa)
# TlsClient/FunsExternal.lean defines each as the Rust documents it, or takes it from x509-verify's
# own extraction.
readonly EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe Bool.Insts.CoreCmpPartialEqBool.ne
  Shared0Slice.Insts.CoreCmpPartialEqArray.eq
  Shared0Slice.Insts.CoreDefaultDefault.default Shared0T.Insts.CoreConvertAsRef.as_ref
  Slice.Insts.CoreCmpPartialEqArray.eq Slice.Insts.CoreConvertAsRefSlice.as_ref
  U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.vec.Vec.Insts.CoreDefaultDefault.default
  alloc.vec.Vec.clear alloc.vec.Vec.reserve_exact alloc.vec.Vec.truncate connection.drop_front
  core.bool.Bool.then_some core.mem.take core.ops.range.RangeInclusive.contains
  core.option.Option.Insts.CoreCloneClone.clone core.option.Option.Insts.CoreCmpPartialEqOption.eq
  core.option.Option.Insts.CoreDefaultDefault.default
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.as_ref
  core.option.Option.unwrap_or_default core.option.OptionShared0T.copied
  core.panicking.panic_bounds_check core.result.Result.is_err core.result.Result.unwrap_or_default
  core.slice.Slice.first
  ct_wipe.wipe.Wipe.Blanket.wipe ecc_field.dit.dit_state.Guard.set ecc_field.dit.dit_state.holds
  roots.octets schedule.ct_equal
  x509_verify.cert.Certificate.decode x509_verify.cert.Name.Insts.CoreCloneClone.clone
  x509_verify.der.DateTime.Insts.CoreCloneClone.clone x509_verify.extensions.Decoded.decode
  x509_verify.extensions.NameConstraints.decode x509_verify.names.Name.matches
  x509_verify.path.TrustAnchor.from_certificate
  x509_verify.path.TrustAnchor.with_applied_constraints x509_verify.path.verify_server
  x509_verify.scan.each x509_verify.scan.position x509_verify.signature.PublicKey.decode
  x509_verify.signature.PublicKey.octets)
readonly RELATIVE_SOURCES=true

# The wasm32 extraction, with `simd128` as the browser worker builds it. The crate's one `#[cfg]`
# (`target_has_atomic = "ptr"`) holds there as on the host, so the code is the host's; ecc-field's
# DIT guard is the one for a target without DIT, and x509-verify's functions are its wasm32
# extraction's (TlsClient/Wasm32/FunsExternal.lean).
readonly EXTRACTIONS=(Wasm32 X86 Armv7 I686)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_NAMESPACE=tls_client.wasm32
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
# Every type but the DIT guard is the host's.
readonly Wasm32_HOST_TYPES=(ct_wipe.wipe.Wipe ct_wipe.wipe.Plain rsa_verify.asn1.Integer
  rsa_verify.hash_id.HashId rsa_verify.x509.ParamsError rsa_verify.x509.PssParamsId
  rsa_verify.x509.AlgorithmError rsa_verify.x509.KeyAlgorithm rsa_verify.x509.UseError
  x509_verify.der.Class x509_verify.der.Tag x509_verify.reader.Element
  x509_verify.cert.AlgorithmIdentifier x509_verify.cert.Name x509_verify.der.DateTime
  x509_verify.cert.Validity x509_verify.der.BitString x509_verify.cert.Spki
  x509_verify.cert.Extensions x509_verify.cert.TbsCertificate x509_verify.cert.Certificate
  x509_verify.der.DerError x509_verify.error.Error x509_verify.extensions.BasicConstraints
  x509_verify.extensions.NameConstraints x509_verify.extensions.Decoded
  x509_verify.path.AnchorKey x509_verify.path.TrustAnchor x509_verify.path.ReferenceId
  x509_verify.signature.Scheme x509_verify.signature.Verifier x509_verify.scan.Test
  x509_verify.scan.Step x509_verify.signature.Curve x509_verify.signature.MlDsaSet
  x509_verify.signature.PublicKey group.NamedGroup cache.GroupCache cache.NoCache cache.Entry
  cache.FixedGroupCache checks.Offer error.Bound error.Reason error.AlertDescription error.Error
  messages.Extension messages.Extensions messages.ServerHello checks.RetryRequest codec.Reader
  checks.Selection client.ServerName client.OwnedName suite.CipherSuite client.Config
  client.Status schedule.Secret handshake.Connected messages.Spans suite.HashAlg
  transcript.Transcript handshake.OfferData handshake.Keys handshake.WaitCertificateVerify
  handshake.RetryParams handshake.Prior group.KeyShare handshake.WaitServerHello handshake.State
  connection.Phase record.Protection connection.Io connection.Connection client.Client
  suite.Aead provider.ProviderError provider.KemSecret provider.EcdhSecret provider.RecordKey
  provider.TranscriptHash group.MlKem group.Ecdh provider.Provider messages.Chain
  verify.Authenticator handshake.Env codec.Overflow codec.Writer messages.Entry
  codec.Writer.end_vector.closure codec.Writer.uint.closure messages.KeyShareEntry
  messages.ClientHelloFields handshake.Publics group.KeyShare.generate.closure_1
  group.KeyShare.generate.closure group.Parts record.ContentType record.Header
  schedule.LabelError connection.OnPiece record.Protection.seal.closure connection.OnMessage
  machine.Received machine.Phase transcript.Digest schedule.TrafficKeys
  record.Protection.new.closure messages.CertificateVerify messages.MessageKind
  messages.Certificate messages.CertificateRequest group.KeyShare.agree.closure
  record.Protection.open.closure connection.resume.Sent handshake.resume.Offered
  handshake.resume.Retry handshake.resume.Drawn inbox.Version inbox.Taken inbox.Seen inbox.Inbox
  link.hello.LinkHello link.hello.Extensions link.leaf.leaf_key.closure_2
  link.leaf.leaf_key.closure_1 link.leaf.leaf_key.closure link.LinkConfig link.Hello
  prf.PrfError prf.PrfProvider tls12.record.Protection12 tls12.handshake.Schemes
  tls12.handshake.Offer12 tls12.CipherSuite12 tls12.handshake.Connected12 tls12.handshake.Wiped
  tls12.handshake.Base tls12.handshake.WaitFinished tls12.handshake.WaitDone
  tls12.handshake.WaitKeyExchange tls12.handshake.State12 tls12.connection.Phase12
  tls12.connection.Connection12 link.Link link.LinkClient link.start.closure_4
  link.start.closure_3 link.start.closure_2 link.start.closure_1 link.start.closure
  tls12.connection.OnMessage12 tls12.handshake.KeyBlock tls12.handshake.Flight tls12.Signer
  tls12.messages.ServerKeyExchange tls12.messages.ServerHelloExtensions
  tls12.messages.ServerHello12 link.retried.closure prf.Hmac roots.applied.Applied
  roots.applied.Holds roots.Octets roots.Root roots.RootStore roots.Issuers roots.Intermediates
  roots.Named roots.Reach verify.ServerVerifier verify.Copied
  verify.Authenticator.authenticate.closure_2 verify.Authenticator.authenticate.closure_1
  verify.Authenticator.authenticate.closure verify.WebPkiVerifier verify.Either
  versions.dual.Hello versions.dual.Phase versions.dual.Core versions.dual.Dual versions.Mode
  versions.Client versions.View)
readonly Wasm32_EXTERNAL_TYPES=(alloc.sync.Arc x509_verify.mtc.MtcCa)
readonly Wasm32_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]/dit_state/no_dit}")

# The x86_64 extraction. It is the host's code but for ecc-field's DIT guard, the one for a target
# without DIT, and x509-verify's functions, its x86_64 extraction's (TlsClient/X86/FunsExternal.lean).
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=tls_client.x86
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly X86_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly X86_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly X86_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")

# Android's 32-bit ARM and i686 extractions, the same as x86_64's over x509-verify's extractions for
# each (TlsClient/Armv7/FunsExternal.lean, TlsClient/I686/FunsExternal.lean). Charon's toolchain
# has no rust-std for either, so cargo builds core and alloc from its rust-src.
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=tls_client.armv7
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Armv7_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly Armv7_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=tls_client.i686
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly I686_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly I686_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")

# x509-verify's and rsa-verify's extractions declare their types, so their functions and proofs
# apply to the client's.
extraction_extra() {
  share_types "$1" x509_verify "$REPO/libs/x509/crates/x509-verify/lean/X509Verify/Types.lean"
  share_types "$1" rsa_verify "$REPO/libs/rsa/crates/rsa-verify/lean/RsaVerify/Types.lean"
}

lean_check "$@"
