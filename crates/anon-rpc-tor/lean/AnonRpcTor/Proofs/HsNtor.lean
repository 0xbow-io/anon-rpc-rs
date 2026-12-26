/-
`onion/ntor.rs`'s onion service handshake client against rend-spec-v3's NTOR-WITH-EXTRA-DATA
(`Spec.HsNtor`): the MACs it computes are `MAC(rend_secret_hs_input, t_hsenc)`,
`MAC(rend_secret_hs_input, t_hsverify)` and `MAC(auth_input, t_hsmac)`, each SHA3-256 from
keccak-kmac's theorems.
-/
import AnonRpcTor.Funs
import AnonRpcTor.Proofs.AuthPrims
import AnonRpcTor.Spec.HsNtor
import AnonRpcTor.Proofs.Octets

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.HsNtor

open keccak_kmac.Sponge (b8)
open AnonRpcTor.Spec AnonRpcTor.Proofs

/-- The octets of an extracted byte list. -/
abbrev oct (l : List Std.U8) : List UInt8 := l.map b8

theorem protoid_eq : oct onion.ntor.PROTOID.val = Spec.HsNtor.PROTOID := by
  simp [onion.ntor.PROTOID, Spec.HsNtor.PROTOID]; decide +kernel

theorem oct_nats (l : List Std.U8) : oct l = (nats l).map UInt8.ofNat := by
  simp only [oct, nats, List.map_map]
  congr 1
  funext x
  apply UInt8.toNat_inj.mp
  simp [b8]

theorem u64_to_be_val (x : Std.U64) : be (nats (core.num.U64.to_be_bytes x).val) = x.val := by
  simp only [nats, core.num.U64.to_be_bytes, Array.from_val]
  rw [List.map_map]
  exact be_toBEBytes (by decide) _

theorem htonll_eq (x : Std.U64) :
    oct (core.num.U64.to_be_bytes x).val = Spec.HsNtor.htonll x.val := by
  have hl : (nats (core.num.U64.to_be_bytes x).val).length = 8 := by simp
  have := beBytes_be _ (octets_nats (core.num.U64.to_be_bytes x).val)
  rw [hl, u64_to_be_val] at this
  rw [oct_nats, ← this]
  rfl

/-- `secret_mac` is `MAC(rend_secret_hs_input, message)`. -/
theorem secret_mac_spec (self : onion.ntor.HsNtorClient) (sy sb sk : Array Std.U8 32#usize)
    (message : Slice Std.U8) :
    onion.ntor.HsNtorClient.secret_mac self sy sb sk message ⦃ t =>
      oct t.val = Spec.HsNtor.MAC (oct sy.val ++ oct sb.val ++ oct self.service.auth_key.val ++
        oct self.service.enc_key.val ++ oct self.public.val ++ oct sk.val ++ Spec.HsNtor.PROTOID)
        (oct message.val) ⦄ := by
  unfold onion.ntor.HsNtorClient.secret_mac
  have hp : onion.ntor.PROTOID.len = 33#usize := by
    apply UScalar.eq_of_val_eq; simp [onion.ntor.PROTOID]
  have hpl : Spec.HsNtor.PROTOID.length = 33 := by decide +kernel
  have hpv : onion.ntor.PROTOID.val.length = 33 := by simp [onion.ntor.PROTOID]
  simp only [onion.ntor.SECRET_INPUT_LEN, onion.keys.KEY_LEN, lift, bind_ok, hp]
  step*
  · show List.map b8 t.val = _
    rw [t_post]
    have hi : (UScalar.cast UScalarTy.U64 i).val = 225 := by
      simp only [UScalar.cast_val_eq, i_post, x_post]; decide
    simp only [Spec.HsNtor.MAC, Spec.HsNtor.sha3, Spec.HsNtor.ba, List.nil_append, Array.to_slice,
      Slice.from_val]
    congr 3
    simp only [htonll_eq, hi, List.append_assoc, List.length_append, List.length_map,
      Array.property, hpl, ← protoid_eq, hpv]
    rfl

theorem server_eq : oct onion.ntor.SERVER.val = Spec.HsNtor.SERVER := by
  simp [onion.ntor.SERVER, Spec.HsNtor.SERVER]; decide +kernel

theorem t_hsmac_eq : oct onion.ntor.T_HSMAC.val = Spec.HsNtor.t_hsmac := by
  simp [onion.ntor.T_HSMAC, Spec.HsNtor.t_hsmac, Spec.HsNtor.PROTOID]; decide +kernel

theorem t_hsenc_eq : oct onion.ntor.T_HSENC.val = Spec.HsNtor.t_hsenc := by
  simp [onion.ntor.T_HSENC, Spec.HsNtor.t_hsenc, Spec.HsNtor.PROTOID]; decide +kernel

theorem t_hsverify_eq : oct onion.ntor.T_HSVERIFY.val = Spec.HsNtor.t_hsverify := by
  simp [onion.ntor.T_HSVERIFY, Spec.HsNtor.t_hsverify, Spec.HsNtor.PROTOID]; decide +kernel

theorem m_hsexpand_eq : oct onion.ntor.M_HSEXPAND.val = Spec.HsNtor.m_hsexpand := by
  simp [onion.ntor.M_HSEXPAND, Spec.HsNtor.m_hsexpand, Spec.HsNtor.PROTOID]; decide +kernel

/-- `auth_mac` is `MAC(auth_input, t_hsmac)` with
`auth_input = verify | AUTH_KEY | B | Y | X | PROTOID | "Server"`. -/
theorem auth_mac_spec (self : onion.ntor.HsNtorClient) (verify sk : Array Std.U8 32#usize) :
    onion.ntor.HsNtorClient.auth_mac self verify sk ⦃ t =>
      oct t.val = Spec.HsNtor.MAC (oct verify.val ++ oct self.service.auth_key.val ++
        oct self.service.enc_key.val ++ oct sk.val ++ oct self.public.val ++ Spec.HsNtor.PROTOID ++
        Spec.HsNtor.SERVER) Spec.HsNtor.t_hsmac ⦄ := by
  unfold onion.ntor.HsNtorClient.auth_mac
  have hp : onion.ntor.PROTOID.len = 33#usize := by
    apply UScalar.eq_of_val_eq; simp [onion.ntor.PROTOID]
  have hs : onion.ntor.SERVER.len = 6#usize := by
    apply UScalar.eq_of_val_eq; simp [onion.ntor.SERVER]
  have hpl : Spec.HsNtor.PROTOID.length = 33 := by decide +kernel
  have hsl : Spec.HsNtor.SERVER.length = 6 := by decide +kernel
  have hpv : onion.ntor.PROTOID.val.length = 33 := by simp [onion.ntor.PROTOID]
  have hsv : onion.ntor.SERVER.val.length = 6 := by simp [onion.ntor.SERVER]
  simp only [onion.ntor.AUTH_INPUT_LEN, onion.keys.KEY_LEN, onion.ntor.MAC_LEN, lift, bind_ok, hp,
    hs]
  step*
  · show List.map b8 t.val = _
    rw [t_post]
    have hi : (UScalar.cast UScalarTy.U64 i).val = 199 := by
      simp only [UScalar.cast_val_eq, i_post]
      scalar_tac
    simp only [Spec.HsNtor.MAC, Spec.HsNtor.sha3, Spec.HsNtor.ba, List.nil_append, Array.to_slice,
      Slice.from_val]
    congr 3
    simp only [htonll_eq, hi, List.append_assoc, List.length_append, List.length_map,
      Array.property, hpl, hsl, ← protoid_eq, ← server_eq, ← t_hsmac_eq, hpv, hsv]
    rfl

/-- `keyed` has absorbed `htonll(len(key)) | key`: the prefix of rend-spec-v3's `MAC`. A usize
length is below `2^64`, so the code's `u64::MAX` fallback is never taken. -/
theorem keyed_spec (key : Slice Std.U8) :
    onion.ntor.keyed key ⦃ s => Sha3Has s (Spec.HsNtor.htonll key.val.length ++ oct key.val) ⦄ := by
  unfold onion.ntor.keyed U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
    core.num.tryFromUScalar
  have hk : (Slice.len key).val ≤ UScalar.max .U64 := by
    have h1 := key.property
    have h2 : Usize.max ≤ U64.max := by
      rcases Usize.bounds_eq with h | h <;> rw [h] <;>
        simp [U32.max, U64.max, U32.numBits, U64.numBits]
    simp only [Slice.len_val]
    exact le_trans h1 (by simpa [UScalar.max, U64.max] using h2)
  simp only [hk, ↓reduceIte, lift, bind_ok, core.result.Result.unwrap_or]
  step*
  have hv : (UScalar.cast UScalarTy.U64 (Slice.len key)).val = key.val.length := by
    simp [UScalar.cast_val_eq]; scalar_tac
  simpa [Array.to_slice, htonll_eq, hv] using s_post

end AnonRpcTor.Proofs.HsNtor
