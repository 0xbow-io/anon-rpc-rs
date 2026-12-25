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
  crate::client crate::verify crate::roots crate::cache crate::versions)
# The wipes call ct-wipe, whose volatile stores and assembly barrier stay out of the extraction:
# TlsClient/FunsExternal.lean defines each as the zeros it writes. `ct_equal` is one call of
# ct-choice's slice compare, which FunsExternal.lean writes with that crate's extraction.
# `octets` reads a borrow held in an enum through a shared borrow, which Aeneas doesn't
# translate: FunsExternal.lean defines it as the slice of either variant.
# `drop_front` is one `Vec::drain`, which Aeneas's library doesn't model, and `reserve_exact` changes
# only the capacity, which it doesn't model either.
# No extracted function calls the derived `Hash` and `Debug` impls, or the `Clone` of a `Config`.
# The `resume` modules only hand a buffered hello to a handshake state and a connection, for the
# Tor link client and the client that offers TLS 1.2 too; the specification's client never reaches
# them. That client, `versions::dual` with its `hello` codec, and the TLS 1.2 PRF that
# `Client::with_tls12` asks of its provider stay opaque, so the theorems about `versions::Client`
# cover the TLS 1.3 client that `Client::new` returns.
readonly CHARON_ARGS=(--opaque ct_wipe --opaque tls_client::versions::dual
  --opaque tls_client::versions::hello --opaque tls_client::prf
  --opaque tls_client::schedule::ct_equal
  --opaque tls_client::connection::drop_front --opaque tls_client::roots::octets
  --exclude 'tls_client::handshake::resume' --exclude 'tls_client::connection::resume'
  --exclude '{impl core::clone::Clone for tls_client::client::Config}'
  --exclude '{impl core::hash::Hash for _}' --exclude '{impl core::fmt::Debug for _}')
# TlsClient/TypesExternal.lean takes `MtcCa` from x509-verify's own extraction and defines `Arc`.
# `Guard` is the aarch64 DIT guard that ecc-field picks on this host; it and `Dual` are opaque.
readonly EXTERNAL_TYPES=(alloc.sync.Arc ecc_field.dit.dit_state.Guard versions.dual.Dual
  x509_verify.mtc.MtcCa)
# TlsClient/FunsExternal.lean defines each as the Rust documents it, or takes it from x509-verify's
# own extraction.
readonly EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe Bool.Insts.CoreCmpPartialEqBool.ne
  Shared0Slice.Insts.CoreCmpPartialEqArray.eq Shared0T.Insts.CoreConvertAsRef.as_ref
  Slice.Insts.CoreCmpPartialEqArray.eq Slice.Insts.CoreConvertAsRefSlice.as_ref
  U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref
  alloc.vec.Vec.clear alloc.vec.Vec.reserve_exact alloc.vec.Vec.truncate connection.drop_front
  core.bool.Bool.then_some core.ops.range.RangeInclusive.contains
  core.option.Option.Insts.CoreCloneClone.clone
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.option.Option.as_ref
  core.panicking.panic_bounds_check core.result.Result.is_err
  ct_wipe.wipe.Wipe.Blanket.wipe ecc_field.dit.dit_state.Guard.set roots.octets schedule.ct_equal
  versions.dual.Dual.alpn_protocol versions.dual.Dual.cipher_suite versions.dual.Dual.close
  versions.dual.Dual.consume_output versions.dual.Dual.error versions.dual.Dual.export
  versions.dual.Dual.has_plaintext versions.dual.Dual.input versions.dual.Dual.negotiated_group
  versions.dual.Dual.new versions.dual.Dual.output versions.dual.Dual.peer_closed
  versions.dual.Dual.read versions.dual.Dual.release_buffers versions.dual.Dual.status
  versions.dual.Dual.suite_code versions.dual.Dual.version versions.dual.Dual.write
  x509_verify.cert.Certificate.decode
  x509_verify.cert.Name.Insts.CoreCloneClone.clone x509_verify.extensions.NameConstraints.decode
  x509_verify.names.Name.matches x509_verify.path.TrustAnchor.from_certificate
  x509_verify.path.TrustAnchor.with_applied_constraints x509_verify.path.verify_server
  x509_verify.scan.each x509_verify.scan.position x509_verify.signature.PublicKey.decode
  x509_verify.signature.PublicKey.octets)
readonly RELATIVE_SOURCES=true

# x509-verify's and rsa-verify's extractions declare their types, so their functions and proofs
# apply to the client's.
extraction_extra() {
  share_types "$1" x509_verify "$REPO/libs/x509/crates/x509-verify/lean/X509Verify/Types.lean"
  share_types "$1" rsa_verify "$REPO/libs/rsa/crates/rsa-verify/lean/RsaVerify/Types.lean"
}

lean_check "$@"
