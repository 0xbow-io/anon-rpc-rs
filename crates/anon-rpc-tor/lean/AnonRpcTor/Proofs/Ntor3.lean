/-
`handshake.rs`'s ntor v3 client against tor-spec section 5.1.4.3 (`Spec.Ntor3`): `sha3_tweaked`
absorbs `ENCAP(t)`, so the hashes the client finishes with are `H(secret_input, t)` and
`H(auth_input, t_auth)`, each SHA3-256 from keccak-kmac's theorems.
-/
import AnonRpcTor.Proofs.HsNtor
import AnonRpcTor.Spec.Ntor3

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Ntor3

open keccak_kmac.Sponge (b8)
open AnonRpcTor.Spec AnonRpcTor.Proofs
open AnonRpcTor.Proofs.HsNtor (oct htonll_eq)

theorem len_cast (d : Slice Std.U8) :
    (UScalar.cast UScalarTy.U64 (Slice.len d)).val = d.val.length := by
  have hk : (Slice.len d).val ≤ UScalar.max .U64 := by
    have h1 := d.property
    have h2 : Usize.max ≤ U64.max := by
      rcases Usize.bounds_eq with h | h <;> rw [h] <;>
        simp [U32.max, U64.max, U32.numBits, U64.numBits]
    simp only [Slice.len_val]
    exact le_trans h1 (by simpa [UScalar.max, U64.max] using h2)
  simp [UScalar.cast_val_eq]; scalar_tac

/-- `encap_len(d)` is `htonll(len(d))`. -/
@[step] theorem encap_len_spec (d : Slice Std.U8) :
    handshake.encap_len d ⦃ a => oct a.val = Spec.HsNtor.htonll d.val.length ⦄ := by
  unfold handshake.encap_len
  simp only [lift, bind_ok, WP.spec_ok]
  rw [htonll_eq, len_cast]

/-- `sha3_tweaked(t)` has absorbed `ENCAP(t)`. -/
@[step] theorem sha3_tweaked_spec (t : Slice Std.U8) :
    handshake.sha3_tweaked t ⦃ h => Sha3Has h (Spec.Ntor3.ENCAP (oct t.val)) ⦄ := by
  unfold handshake.sha3_tweaked
  simp only [lift, bind_ok]
  step*
  have e : [] ++ List.map b8 a.to_slice.val ++ List.map b8 t.val = Spec.Ntor3.ENCAP (oct t.val) := by
    rw [List.nil_append, Array.val_to_slice]
    show oct a.val ++ oct t.val = _
    rw [a_post, Spec.Ntor3.ENCAP, List.length_map]
  rw [← e]; exact h_post

theorem protoid_eq : oct handshake.NTOR3_PROTOID.val = Spec.Ntor3.PROTOID := by
  simp [handshake.NTOR3_PROTOID, Spec.Ntor3.PROTOID]; decide +kernel

theorem t_key_seed_eq : oct handshake.NTOR3_T_KEY_SEED.val = Spec.Ntor3.t_key_seed := by
  simp [handshake.NTOR3_T_KEY_SEED, Spec.Ntor3.t_key_seed, Spec.Ntor3.PROTOID]; decide +kernel

theorem t_verify_eq : oct handshake.NTOR3_T_VERIFY.val = Spec.Ntor3.t_verify := by
  simp [handshake.NTOR3_T_VERIFY, Spec.Ntor3.t_verify, Spec.Ntor3.PROTOID]; decide +kernel

theorem t_auth_eq : oct handshake.NTOR3_T_AUTH.val = Spec.Ntor3.t_auth := by
  simp [handshake.NTOR3_T_AUTH, Spec.Ntor3.t_auth, Spec.Ntor3.PROTOID]; decide +kernel

/-- `secret_hash(t, Y·x, Y, VER)` is `H(secret_input, t)`. -/
theorem secret_hash_spec (self : handshake.Ntor3Client) (tweak : Slice Std.U8)
    (sy sk : Array Std.U8 32#usize) (ver : Slice Std.U8) :
    handshake.Ntor3Client.secret_hash self tweak sy sk ver ⦃ t =>
      oct t.val = Spec.Ntor3.H (Spec.Ntor3.secretInput (oct sy.val) (oct self.shared_b.val)
        (oct self.relay.ed_id.val) (oct self.relay.onion_key.val) (oct self.public.val)
        (oct sk.val) (oct ver.val)) (oct tweak.val) ⦄ := by
  unfold handshake.Ntor3Client.secret_hash
  simp only [lift, bind_ok]
  step with sha3_tweaked_spec as ⟨hash, hh⟩
  simp only [Spec.Ntor3.H]
  generalize Spec.Ntor3.ENCAP (oct tweak.val) = E at hh ⊢
  step*
  show List.map b8 t.val = _
  rw [t_post]
  have a' : List.map b8 a.val = Spec.HsNtor.htonll ver.val.length := a_post
  have p' : List.map b8 handshake.NTOR3_PROTOID.val = Spec.Ntor3.PROTOID := protoid_eq
  simp only [Array.val_to_slice, List.nil_append, a', p']
  simp only [Spec.Ntor3.H, Spec.Ntor3.secretInput, Spec.HsNtor.sha3, Spec.HsNtor.ba,
    Spec.Ntor3.ENCAP, List.append_assoc, List.length_map]

/-- `auth_hash(verify, Y, ENCRYPTED_MSG)` is `H(auth_input, t_auth)`. -/
theorem auth_hash_spec (self : handshake.Ntor3Client) (verify sk : Array Std.U8 32#usize)
    (enc : Slice Std.U8) :
    handshake.Ntor3Client.auth_hash self verify sk enc ⦃ t =>
      oct t.val = Spec.Ntor3.H (Spec.Ntor3.authInput (oct verify.val) (oct self.relay.ed_id.val)
        (oct self.relay.onion_key.val) (oct sk.val) (oct self.public.val)
        (oct self.message_mac.val) (oct enc.val)) Spec.Ntor3.t_auth ⦄ := by
  unfold handshake.Ntor3Client.auth_hash
  simp only [lift, bind_ok]
  step*
  show List.map b8 t.val = _
  rw [t_post]
  have a' : List.map b8 a.val = Spec.HsNtor.htonll enc.val.length := a_post
  have p' : List.map b8 handshake.NTOR3_PROTOID.val = Spec.Ntor3.PROTOID := protoid_eq
  have s' : List.map b8 (Array.make 6#usize [83#u8, 101#u8, 114#u8, 118#u8, 101#u8, 114#u8]
      (by simp)).val = Spec.HsNtor.SERVER := by simp [Spec.HsNtor.SERVER]; decide +kernel
  simp only [Array.val_to_slice, List.nil_append, a', p', s', t_auth_eq]
  simp only [Spec.Ntor3.H, Spec.Ntor3.authInput, Spec.HsNtor.sha3, Spec.HsNtor.ba,
    Spec.Ntor3.ENCAP, List.append_assoc, List.length_map]

end AnonRpcTor.Proofs.Ntor3
