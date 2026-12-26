/-
The auth group's externals against their crates' theorems. `macs_equal` is ct-choice's `ct_eq`
on two 32-octet arrays, and ct-choice proves its difference zero exactly when the arrays are
equal (`ct_choice.array_ct_difference_spec`). The X25519 entries are x25519's own functions, which
its package proves equal to RFC 7748's `X25519` (`x25519.x25519_spec`,
`x25519.x25519_base_rfc_spec`) and the all-zero check of section 6.1
(`x25519.is_contributory_spec`). The SHA3-256 entries are keccak-kmac's hasher, which its package
proves absorbs what `update` takes and finishes with FIPS 202's SHA3-256
(`keccak_kmac.Sponge.absorb_api`, `keccak_kmac.Sponge.sha3_256_finalize`).
-/
import AnonRpcTor.External.Auth
import Ct.Proofs.Collections
import X25519.Proofs.LadderX25519
import X25519.Proofs.X25519Group
import X25519.Proofs.X25519Contributory
import KeccakKmac.Proofs.Sponge

open Aeneas Aeneas.Std Result

namespace AnonRpcTor.Proofs

theorem u8CtEq_distinguishes : ct_choice.Distinguishes anon_rpc_tor.u8CtEq := by
  intro a b
  exact ct_choice.u8_ct_difference_spec a b

/-- `macs_equal` is true exactly when the two MACs are equal. -/
@[step] theorem macs_equal_spec (a b : Array Std.U8 32#usize) :
    anon_rpc_tor.handshake.macs_equal a b ⦃ c => ct_choice.IsChoice c (decide (a = b)) ⦄ := by
  unfold anon_rpc_tor.handshake.macs_equal
  step with ct_choice.array_ct_difference_spec _ u8CtEq_distinguishes a b as ⟨d, hd⟩
  step with ct_choice.from_zero_spec d as ⟨c, hc⟩
  unfold ct_choice.Differs at hd
  have : (d.val == 0) = decide (a = b) := by
    by_cases h : a = b <;> simp [h, hd]
  rw [← this]; exact hc

/-- `x25519` is RFC 7748's `X25519`. -/
@[step] theorem x25519_spec (k u : Array Std.U8 32#usize) :
    _root_.x25519.x25519 k u ⦃ out =>
      ecc_25519.octets out = Ecc.Spec.X25519.x25519 (ecc_25519.octets k) (ecc_25519.octets u) ⦄ :=
  x25519.x25519_spec k u

/-- `x25519_base` is RFC 7748's `X25519` of the base point 9. -/
@[step] theorem x25519_base_spec (k : Array Std.U8 32#usize) :
    _root_.x25519.x25519_base k ⦃ out =>
      ecc_25519.octets out = Ecc.Spec.X25519.x25519Base (ecc_25519.octets k) ⦄ :=
  x25519.x25519_base_rfc_spec k

/-- `is_contributory` is true exactly when some octet of the shared secret is not zero. -/
@[step] theorem is_contributory_spec (s : Array Std.U8 32#usize) :
    _root_.x25519.is_contributory s ⦃ c =>
      ecc_25519.Ch c (∃ k < 32, (s.val.getD k 0#u8).val ≠ 0) ⦄ :=
  x25519.is_contributory_spec s

/-- What a SHA3-256 hasher has absorbed. -/
def Sha3Has (s : _root_.keccak_kmac.fips202.Sha3_256) (M : List UInt8) : Prop :=
  keccak_kmac.Sponge.Absorbed (R := 136#usize) s M

/-- `Sha3_256::new` has absorbed nothing. -/
@[step] theorem sha3_new_spec : _root_.keccak_kmac.fips202.Sha3_256.new ⦃ s => Sha3Has s [] ⦄ := by
  obtain ⟨s, hs, ha⟩ := keccak_kmac.Sponge.new_spec 136#usize (by decide)
    (keccak_kmac.Sponge.rate_valid _ (by decide) (by decide) (by decide))
  unfold keccak_kmac.fips202.Sha3_256.new
  rw [hs, bind_ok, WP.spec_ok]
  exact ha

/-- `Sha3_256::update` appends what it takes. -/
@[step] theorem sha3_update_spec (s : _root_.keccak_kmac.fips202.Sha3_256) (M : List UInt8)
    (d : Slice Std.U8) (h : Sha3Has s M) :
    _root_.keccak_kmac.fips202.Sha3_256.update s d ⦃ s' =>
      Sha3Has s' (M ++ d.val.map keccak_kmac.Sponge.b8) ⦄ := by
  obtain ⟨s', hs', ha⟩ := keccak_kmac.Sponge.absorb_api s M d (by decide) h
  unfold keccak_kmac.fips202.Sha3_256.update
  rw [hs', bind_ok, WP.spec_ok]
  exact ha

/-- `Sha3_256::finalize` is FIPS 202's SHA3-256 of what the hasher absorbed. -/
@[step] theorem sha3_finalize_spec (s : _root_.keccak_kmac.fips202.Sha3_256)
    (M : List UInt8) (h : Sha3Has s M) :
    _root_.keccak_kmac.fips202.Sha3_256.finalize s ⦃ out =>
      out.val.map keccak_kmac.Sponge.b8 = (Keccak.Spec.Bytes.sha3_256 ⟨M.toArray⟩).data.toList ⦄ := by
  rw [keccak_kmac.Sponge.sha3_256_finalize s ⟨M.toArray⟩ (by unfold Sha3Has at h; simpa using h),
    WP.spec_ok]
  have e : ∀ l : List UInt8, (l.map keccak_kmac.Sponge.ofb8).map keccak_kmac.Sponge.b8 = l :=
    keccak_kmac.Sponge.map_b8_ofb8
  simp only [keccak_kmac.Sponge.arrOf, Array.make, Array.from_val]
  exact e _

end AnonRpcTor.Proofs
