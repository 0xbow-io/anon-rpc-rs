/-
`src/rfc6979.rs` against the specification's RFC 6979 §3.2 (`Ecc.Spec.Rfc6979`), with sha2-hmac's
HMAC-SHA-256 proofs, for a group order of 256 bits. `Nonces::new` reaches the state step h starts
from (`new_spec`), `candidate` runs steps h.1 to h.3 (`candidate_spec`) and `reject` the end of
step h.3 (`reject_spec`), so a signer that calls them in turn runs `Rfc6979.candidates`
(`candidates_succ`).
-/
import EccEcdsa.Funs
import EccEcdsa.Proofs.DerDecode
import Sha2Hmac.Proofs.Inst256
import Ecc.Spec.Rfc6979

open Aeneas Aeneas.Std Result WP
open Ecc.Spec Ecc.Spec.Rfc6979 Ecc.Spec.Ecdsa

namespace ecc_ecdsa.Rfc

/-- HMAC-SHA-256 of the SHA-2 specification (FIPS 198-1), on octet strings. -/
def hmacSha256 (K m : Bytes) : Bytes :=
  (Sha2.Spec.hmac Sha2.Spec.HashFunction.sha256 (Sha2Hmac.Model.bytes K)
    (Sha2Hmac.Model.bytes m)).data.toList

theorem hmacSha256_eq (K m : Bytes) :
    hmacSha256 K m = Sha2Hmac.HmacP.hmacL Sha2.Spec.HashFunction.sha256 K m := by
  unfold hmacSha256
  rw [Sha2Hmac.HmacP.hmac_eq Sha2.Spec.HashFunction.sha256 Sha2Hmac.C256.lawful256.hLB
    Sha2Hmac.C256.lawful256.hHL]
  simp [Sha2Hmac.Model.bytes]

theorem hmacSha256_length (K m : Bytes) : (hmacSha256 K m).length = 32 := by
  rw [hmacSha256_eq, Sha2Hmac.HmacP.hmacL,
    Sha2Hmac.HmacP.hl_len Sha2.Spec.HashFunction.sha256 Sha2Hmac.C256.lawful256.hHL]
  rfl

/-- The octet string of a 32-octet array. -/
def oct (a : Array Std.U8 32#usize) : Bytes := a.val.map fun b => UInt8.ofNat b.val

theorem w8_eq (b : Std.U8) : Sha2Hmac.w8 b = UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  rw [Der.ofNat_toNat]
  rfl

theorem map_w8 (l : List Std.U8) : l.map Sha2Hmac.w8 = l.map fun b => UInt8.ofNat b.val :=
  List.map_congr_left fun b _ => w8_eq b

theorem oct_length (a : Array Std.U8 32#usize) : (oct a).length = 32 := by simp [oct]

/-! ## The MAC, with its hash fixed -/

/-- `mac` has absorbed `m` under the key `K`. -/
def Absorbed (K m : List Std.U8)
    (mac : _root_.sha2_hmac.hmac.Hmac _root_.sha2_hmac.sha256.Sha256 (Array Std.U8 32#usize)
      (Array Std.U32 8#usize)) : Prop :=
  Sha2Hmac.HmacP.HAbs Sha2.Spec.HashFunction.sha256
    (fun m h => Sha2Hmac.C256.PAbs Sha2.Spec.Sha256.H0_256 m h.engine)
    (Sha2Hmac.C256.KS Sha2.Spec.Sha256.H0_256) K m mac

/-- This crate's SHA-256 instance carries sha2-hmac's functions. -/
theorem toSha2_eq :
    sha2_hmac.hash.HashFunction.toSha2
      sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328 =
      _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328 := rfl

theorem mac_new_spec (key : Slice Std.U8) :
    sha2_hmac.hmac.Hmac.new_unwiped
      sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328 key
      ⦃ mac => Absorbed key.val [] mac ⦄ := by
  unfold sha2_hmac.hmac.Hmac.new_unwiped
  rw [toSha2_eq]
  exact Sha2Hmac.HmacP.new_unwiped_spec Sha2Hmac.C256.lawful256 key

theorem mac_update_spec (K m : List Std.U8) (mac) (data : Slice Std.U8) (h : Absorbed K m mac)
    (hb : m.length + data.val.length < 2 ^ 63) :
    sha2_hmac.hmac.Hmac.update_unwiped
      sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328 mac data
      ⦃ mac' => Absorbed K (m ++ data.val) mac' ⦄ := by
  unfold sha2_hmac.hmac.Hmac.update_unwiped
  rw [toSha2_eq]
  exact Sha2Hmac.HmacP.update_unwiped_spec Sha2Hmac.C256.lawful256 K m mac data h hb

theorem mac_finalize_spec (K m : List Std.U8) (mac) (h : Absorbed K m mac)
    (hb : m.length < 2 ^ 63) :
    sha2_hmac.hmac.Hmac.finalize_unwiped
      sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328 mac
      ⦃ tag => oct tag = hmacSha256 (K.map fun b => UInt8.ofNat b.val)
        (m.map fun b => UInt8.ofNat b.val) ⦄ := by
  unfold sha2_hmac.hmac.Hmac.finalize_unwiped
  rw [toSha2_eq]
  apply spec_mono (Sha2Hmac.HmacP.finalize_unwiped_spec Sha2Hmac.C256.lawful256 K m mac h hb)
  intro tag ht
  rw [hmacSha256_eq, ← map_w8, ← map_w8, ← ht, map_w8]
  rfl

/-! ## The crate's three MACs -/

theorem hmac_spec (key value : Array Std.U8 32#usize) :
    rfc6979.hmac key value ⦃ t => oct t = hmacSha256 (oct key) (oct value) ⦄ := by
  unfold rfc6979.hmac
  simp only [lift, bind_ok]
  step with mac_new_spec key.to_slice as ⟨m0, h0⟩
  step with mac_update_spec _ _ m0 value.to_slice h0 (by simp) as ⟨m1, h1⟩
  apply spec_mono (mac_finalize_spec _ _ m1 h1 (by simp))
  intro t ht
  simpa [oct] using ht

theorem hmac_separated_spec (key value : Array Std.U8 32#usize) (sep : Std.U8) :
    rfc6979.hmac_separated key value sep
      ⦃ t => oct t = hmacSha256 (oct key) (oct value ++ [UInt8.ofNat sep.val]) ⦄ := by
  unfold rfc6979.hmac_separated
  simp only [lift, bind_ok]
  step with mac_new_spec key.to_slice as ⟨m0, h0⟩
  step with mac_update_spec _ _ m0 value.to_slice h0 (by simp) as ⟨m1, h1⟩
  step with mac_update_spec _ _ m1 (Array.make 1#usize [sep]).to_slice h1 (by simp) as ⟨m2, h2⟩
  apply spec_mono (mac_finalize_spec _ _ m2 h2 (by simp))
  intro t ht
  simpa [oct] using ht

theorem hmac_seeded_spec (key value : Array Std.U8 32#usize) (sep : Std.U8)
    (x h1 : Array Std.U8 32#usize) :
    rfc6979.hmac_seeded key value sep x h1
      ⦃ t => oct t =
        hmacSha256 (oct key) (oct value ++ [UInt8.ofNat sep.val] ++ (oct x ++ oct h1)) ⦄ := by
  unfold rfc6979.hmac_seeded
  simp only [lift, bind_ok]
  step with mac_new_spec key.to_slice as ⟨m0, g0⟩
  step with mac_update_spec _ _ m0 value.to_slice g0 (by simp) as ⟨m1, g1⟩
  step with mac_update_spec _ _ m1 (Array.make 1#usize [sep]).to_slice g1 (by simp) as ⟨m2, g2⟩
  step with mac_update_spec _ _ m2 x.to_slice g2 (by simp) as ⟨m3, g3⟩
  step with mac_update_spec _ _ m3 h1.to_slice g3 (by simp) as ⟨m4, g4⟩
  apply spec_mono (mac_finalize_spec _ _ m4 g4 (by simp))
  intro t ht
  simpa [oct] using ht

/-! ## The generator -/

/-- RFC 6979 §3.2 steps b to g: the state `(K, V)` that step h starts from. -/
def start (q d : Nat) (H : Bytes) : Bytes × Bytes :=
  let seed := int2octets q d ++ bits2octets q H
  let V := List.replicate 32 (0x01 : UInt8)
  let K := List.replicate 32 (0x00 : UInt8)
  let K := hmacSha256 K (V ++ [0x00] ++ seed)
  let V := hmacSha256 K V
  let K := hmacSha256 K (V ++ [0x01] ++ seed)
  (K, hmacSha256 K V)

/-- The generation is step h from `start`. -/
theorem generate_eq {α : Type} (q d : Nat) (H : Bytes) (use : Nat → Option α) :
    generate hmacSha256 32 q d H use =
      candidates hmacSha256 32 q use maxCandidates (start q d H).1 (start q d H).2 := by
  unfold generate
  rw [ite_eq_right (by norm_num)]
  rfl

/-- **`Nonces::new` is RFC 6979 §3.2 steps b to g.** -/
theorem new_spec (x h1 : Array Std.U8 32#usize) (q d : Nat) (H : Bytes)
    (hx : oct x = int2octets q d) (hh : oct h1 = bits2octets q H) :
    rfc6979.Nonces.new x h1 ⦃ ns =>
      oct ns.key = (start q d H).1 ∧ oct ns.value = (start q d H).2 ⦄ := by
  unfold rfc6979.Nonces.new
  simp only [ecc_ecdsa.wipe.wipe_frames, bind_ok]
  step with hmac_seeded_spec as ⟨k1, e1⟩
  step with hmac_spec as ⟨v1, e2⟩
  step with hmac_seeded_spec as ⟨k2, e3⟩
  step with hmac_spec as ⟨v2, e4⟩
  have r1 : oct (Array.repeat 32#usize 1#u8) = List.replicate 32 0x01 := by
    simp [oct, Array.repeat]
  have r0 : oct (Array.repeat 32#usize 0#u8) = List.replicate 32 0x00 := by
    simp [oct, Array.repeat]
  rw [hx, hh, r1, r0] at e1
  rw [hx, hh] at e3
  rw [r1] at e2
  unfold start
  simp only [e4, e3, e2, e1]
  exact ⟨rfl, rfl⟩

/-- **`Nonces::candidate` is steps h.1 to h.3**: `V = HMAC_K(V)`, and the candidate is `V`. -/
theorem candidate_spec (ns : rfc6979.Nonces) :
    rfc6979.Nonces.candidate ns ⦃ k ns' =>
      oct k = hmacSha256 (oct ns.key) (oct ns.value) ∧ ns'.key = ns.key ∧ ns'.value = k ⦄ := by
  unfold rfc6979.Nonces.candidate
  simp only [ecc_ecdsa.wipe.wipe_frames, bind_ok]
  step with hmac_spec as ⟨a, ha⟩
  exact ha

/-- **`Nonces::reject` is the end of step h.3**: `K = HMAC_K(V ∥ 0x00)`, `V = HMAC_K(V)`. -/
theorem reject_spec (ns : rfc6979.Nonces) :
    rfc6979.Nonces.reject ns ⦃ ns' =>
      oct ns'.key = hmacSha256 (oct ns.key) (oct ns.value ++ [0x00]) ∧
      oct ns'.value = hmacSha256 (oct ns'.key) (oct ns.value) ⦄ := by
  unfold rfc6979.Nonces.reject
  simp only [ecc_ecdsa.wipe.wipe_frames, bind_ok]
  step with hmac_separated_spec as ⟨a, ha⟩
  step with hmac_spec as ⟨a1, ha1⟩
  exact ⟨by simpa using ha, ha1⟩

/-- One round of step h for a 256-bit order: `T` is one HMAC block and `bits2int(T)` is `T` read
big-endian. -/
theorem candidates_succ {α : Type} (q : Nat) (hq : bitLen q = 256) (use : Nat → Option α)
    (fuel : Nat) (K V : Bytes) :
    candidates hmacSha256 32 q use (fuel + 1) K V =
      match (if 1 ≤ octetsToInteger (hmacSha256 K V) ∧ octetsToInteger (hmacSha256 K V) < q
        then use (octetsToInteger (hmacSha256 K V)) else none) with
      | some a => some a
      | none =>
        candidates hmacSha256 32 q use fuel (hmacSha256 K (hmacSha256 K V ++ [0x00]))
          (hmacSha256 (hmacSha256 K (hmacSha256 K V ++ [0x00])) (hmacSha256 K V)) := by
  have hb : bitsToInt q (hmacSha256 K V) = octetsToInteger (hmacSha256 K V) := by
    unfold bitsToInt
    simp [hq, hmacSha256_length]
  rw [candidates, hq]
  simp only [show (256 + 8 * 32 - 1) / (8 * 32) = 1 from rfl, fillT, List.nil_append, hb]
  rfl

theorem max_candidates_eq : rfc6979.MAX_CANDIDATES.val = maxCandidates := by
  simp [rfc6979.MAX_CANDIDATES, maxCandidates]

end ecc_ecdsa.Rfc
