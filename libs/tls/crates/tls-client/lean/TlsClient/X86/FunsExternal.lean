/-
The functions the x86_64 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.
- x509-verify's functions are its x86_64 extraction's (`X509Verify.X86.Funs`), which its package
  proves equal to the host's.
- ecc-field's DIT guard on a target without DIT: `Guard::set` does nothing and `holds` is true.
- Every other name has no `#[cfg]`, so it resolves, inside the namespace `tls_client.x86`, to
  the host's definition (`TlsClient.FunsExternal`).
-/
module
public import Aeneas
public import TlsClient.X86.Types
public import TlsClient.FunsExternal
public import X509Verify.X86.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace tls_client.x86

@[reducible] def x509_verify.cert.Certificate.decode := @_root_.x509_verify.x86.cert.Certificate.decode

@[reducible] def x509_verify.extensions.Decoded.decode := @_root_.x509_verify.x86.extensions.Decoded.decode

@[reducible] def x509_verify.extensions.NameConstraints.decode := @_root_.x509_verify.x86.extensions.NameConstraints.decode

@[reducible] def x509_verify.names.Name.matches := @_root_.x509_verify.x86.names.Name.matches

@[reducible] def x509_verify.path.TrustAnchor.from_certificate := @_root_.x509_verify.x86.path.TrustAnchor.from_certificate

@[reducible] def x509_verify.path.TrustAnchor.with_applied_constraints := @_root_.x509_verify.x86.path.TrustAnchor.with_applied_constraints

@[reducible] def x509_verify.path.verify_server := @_root_.x509_verify.x86.path.verify_server

@[reducible] def x509_verify.scan.each := @_root_.x509_verify.x86.scan.each

@[reducible] def x509_verify.scan.position := @_root_.x509_verify.x86.scan.position

@[reducible] def x509_verify.signature.PublicKey.decode := @_root_.x509_verify.x86.signature.PublicKey.decode

@[reducible] def x509_verify.signature.PublicKey.octets := @_root_.x509_verify.x86.signature.PublicKey.octets

@[rust_fun "ecc_field::dit::no_dit::{ecc_field::dit::no_dit::Guard}::set"]
def ecc_field.dit.no_dit.Guard.set : Result ecc_field.dit.no_dit.Guard := ok ()

@[rust_fun "ecc_field::dit::no_dit::holds"]
def ecc_field.dit.no_dit.holds : Result Bool := ok true

end tls_client.x86
