/-
`src/prehash.rs` against FIPS 204 §5.4.1's pre-hash functions: `PreHash::oid` is the DER encoding
of the function's OID, and `PreHash::digest` is `PH(M)` in its first `PreHash::digest_len` bytes,
from sha2-hmac's proofs against FIPS 180-4 and keccak-kmac's against FIPS 202.
-/
import MlDsaVerify.Proofs.Keccak
import MlDsaVerify.Proofs.Oid
import Sha2Hmac.Proofs.Hash256
import Sha2Hmac.Proofs.Hash512

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec

namespace MlDsaVerify

/-- The FIPS 204 pre-hash function a Rust `PreHash` names. -/
def phSpec : prehash.PreHash → PreHash
  | .Sha224 => PreHash.SHA224
  | .Sha256 => PreHash.SHA256
  | .Sha384 => PreHash.SHA384
  | .Sha512 => PreHash.SHA512
  | .Sha512_224 => PreHash.SHA512_224
  | .Sha512_256 => PreHash.SHA512_256
  | .Sha3_224 => PreHash.SHA3_224
  | .Sha3_256 => PreHash.SHA3_256
  | .Sha3_384 => PreHash.SHA3_384
  | .Sha3_512 => PreHash.SHA3_512
  | .Shake128 => PreHash.SHAKE128
  | .Shake256 => PreHash.SHAKE256

/-- `PreHash::oid` is the DER encoding of the function's OID (FIPS 204 Algorithm 4 lines 12, 15
and 18 for its three). -/
theorem prehash_oid_spec (ph : prehash.PreHash) :
    ∃ a, prehash.PreHash.oid ph = ok a ∧ bytesOf a.val = (phSpec ph).oid := by
  cases ph <;> exact ⟨_, rfl, by decide⟩

/-- `bytesOf` as the specifications' byte strings. -/
theorem toByteArray_bytesOf_w8 (l : List Std.U8) :
    Sha2Hmac.Model.bytes (l.map Sha2Hmac.w8) = toByteArray (bytesOf l) := by
  rw [Sha2Hmac.Model.bytes, toByteArray, bytesOf_b8]; rfl

theorem toByteArray_bytesOf_k (s : Slice Std.U8) :
    keccak_kmac.Sponge.bytesOf s = toByteArray (bytesOf s.val) := by
  rw [keccak_kmac.Sponge.bytesOf, toByteArray, bytesOf_b8]

theorem bytesOf_of_model (l : List Std.U8) (B : ByteArray)
    (h : Sha2Hmac.Model.bytes (l.map Sha2Hmac.w8) = B) : bytesOf l = B.data.toList := by
  rw [← h, toByteArray_bytesOf_w8]; rfl

theorem bytesOf_arrOf (l : List UInt8) (n : Std.Usize) (h : l.length = n.val) :
    bytesOf (keccak_kmac.Sponge.arrOf l n h).val = l := by
  rw [bytesOf_b8, keccak_kmac.Sponge.arrOf, Array.make_val, List.map_map]
  conv_rhs => rw [← List.map_id l]
  rfl

theorem take_setSlice (l s : List Std.U8) (h : s.length ≤ l.length) :
    (l.setSlice! 0 s).take s.length = s := by
  have hl : (l.setSlice! 0 s).length = l.length := by simp
  apply List.ext_getElem! (by rw [List.length_take, hl]; omega)
  intro i
  by_cases hi : i < s.length
  · rw [List.getElem!_take_of_lt _ _ _ hi, List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
    simp
  · rw [getElem!_neg _ i (by simp; omega), getElem!_neg _ i hi]

/-- `out[..len].copy_from_slice(&h(message))`: the first `len` bytes of `out` become `h`'s digest. -/
theorem copy_digest {n : Std.Usize} (len : Std.Usize) (out : Array Std.U8 64#usize)
    (h : Slice Std.U8 → Result (Array Std.U8 n)) (message : Slice Std.U8) (D : Bytes)
    (hn : n = len) (hl : len.val ≤ 64) (hh : h message ⦃ a => bytesOf a.val = D ⦄) :
    (do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out { «end» := len }
      let a ← h message
      let s1 ← lift (Array.to_slice a)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      ok (index_mut_back s2)) ⦃ r => bytesOf (r.val.take len.val) = D ⦄ := by
  subst hn
  step as ⟨s, back, hs, hsl, hback⟩
  step with hh as ⟨a, ha⟩
  have hal : a.val.length = n.val := a.property
  step as ⟨s1, hs1⟩
  have hs1l : s1.val.length = n.val := by rw [hs1, Array.val_to_slice, hal]
  step as ⟨s2, hs2⟩
  rw [hback, hs2, hs1, Array.val_to_slice, ← hal,
    take_setSlice _ _ (by rw [hal]; have hol : out.val.length = 64 := out.property; omega)]
  exact ha

/-- The SHAKE cases: the XOF writes `out[..len]` in place. -/
theorem xof_digest (len : Std.Usize) (out : Array Std.U8 64#usize)
    (f : Slice Std.U8 → Slice Std.U8 → Result (Slice Std.U8)) (message : Slice Std.U8)
    (D : Nat → Bytes) (hl : len.val ≤ 64)
    (hf : ∀ o, f message o ⦃ o' => bytesOf o'.val = D o.val.length ∧
      o'.val.length = o.val.length ⦄) :
    (do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out { «end» := len }
      let s1 ← f message s
      ok (index_mut_back s1)) ⦃ r => bytesOf (r.val.take len.val) = D len.val ⦄ := by
  step as ⟨s, back, hs, hsl, hback⟩
  have hsl' : s.val.length = len.val := hsl
  step with hf as ⟨s1, hs1, hs1l⟩
  rw [hback]
  have e : s1.val.length = len.val := by rw [hs1l, hsl']
  rw [← e, take_setSlice _ _ (by rw [e]; have hol : out.val.length = 64 := out.property; omega), hs1, hsl', e]

/-- `PreHash::digest` is `PH(M)` in its first `PreHash::digest_len` bytes. -/
theorem prehash_digest_spec (ph : prehash.PreHash) (message : Slice Std.U8) :
    prehash.PreHash.digest ph message ⦃ r => ∃ len, prehash.PreHash.digest_len ph = ok len ∧
      len.val ≤ 64 ∧ bytesOf (r.val.take len.val) = (phSpec ph).digest (bytesOf message.val) ⦄ := by
  have hsha2 : ∀ {n : Std.Usize} (h : Slice Std.U8 → Result (Array Std.U8 n))
      (f : ByteArray → ByteArray), h message ⦃ r => Sha2Hmac.Model.bytes (r.val.map Sha2Hmac.w8) =
        f (Sha2Hmac.Model.bytes (message.val.map Sha2Hmac.w8)) ⦄ →
      h message ⦃ a => bytesOf a.val = (f (toByteArray (bytesOf message.val))).data.toList ⦄ := by
    intro n h f hh
    apply WP.spec_mono hh
    intro a ha
    rw [bytesOf_of_model _ _ ha, toByteArray_bytesOf_w8]
  have hsha3 : ∀ {n : Std.Usize} (h : Slice Std.U8 → Result (Array Std.U8 n)) (f : ByteArray → ByteArray)
      (hl : (f (keccak_kmac.Sponge.bytesOf message)).data.toList.length = n.val),
      h message = ok (keccak_kmac.Sponge.arrOf (f (keccak_kmac.Sponge.bytesOf message)).data.toList n hl) →
      h message ⦃ a => bytesOf a.val = (f (toByteArray (bytesOf message.val))).data.toList ⦄ := by
    intro n h f hl e
    rw [e, WP.spec_ok, bytesOf_arrOf, toByteArray_bytesOf_k]
  have hshake : ∀ (g : Slice Std.U8 → Slice Std.U8 → Result (Slice Std.U8))
      (f : ByteArray → Nat → ByteArray)
      (_ : ∀ L, (f (toByteArray (bytesOf message.val)) L).data.toList.length = L),
      (∀ o, ∃ o', g message o = ok o' ∧ o'.val.map keccak_kmac.Sponge.b8 =
        (f (keccak_kmac.Sponge.bytesOf message) o.val.length).data.toList) →
      ∀ o, g message o ⦃ o' => bytesOf o'.val =
        (f (toByteArray (bytesOf message.val)) o.val.length).data.toList ∧
        o'.val.length = o.val.length ⦄ := by
    intro g f hL hg o
    obtain ⟨o', e, ho⟩ := hg o
    rw [toByteArray_bytesOf_k] at ho
    rw [e, WP.spec_ok]
    refine ⟨by rw [bytesOf_b8, ho], ?_⟩
    have := congrArg List.length ho
    rwa [List.length_map, hL] at this
  unfold prehash.PreHash.digest prehash.PreHash.digest_len
  cases ph
  case Sha224 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 28#usize _ _ message _ rfl (by decide)
      (hsha2 _ _ (Sha2Hmac.C256.sha224_spec message))) fun r hr => ⟨_, rfl, by decide, hr⟩
  case Sha256 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 32#usize _ _ message _ rfl (by decide)
      (hsha2 _ _ (Sha2Hmac.C256.sha256_spec message))) fun r hr => ⟨_, rfl, by decide, hr⟩
  case Sha384 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 48#usize _ _ message _ rfl (by decide)
      (hsha2 _ _ (Sha2Hmac.C512.sha384_spec message))) fun r hr => ⟨_, rfl, by decide, hr⟩
  case Sha512 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 64#usize _ _ message _ rfl (by decide)
      (hsha2 _ _ (Sha2Hmac.C512.sha512_spec message))) fun r hr => ⟨_, rfl, by decide, hr⟩
  case Sha512_224 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 28#usize _ _ message _ rfl (by decide)
      (hsha2 _ _ (Sha2Hmac.C512.sha512_224_spec message))) fun r hr => ⟨_, rfl, by decide, hr⟩
  case Sha512_256 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 32#usize _ _ message _ rfl (by decide)
      (hsha2 _ _ (Sha2Hmac.C512.sha512_256_spec message))) fun r hr => ⟨_, rfl, by decide, hr⟩
  case Sha3_224 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 28#usize _ _ message _ rfl (by decide)
      (hsha3 _ Keccak.Spec.Bytes.sha3_224 _ (keccak_kmac.Sponge.sha3_224_spec message)))
      fun r hr => ⟨_, rfl, by decide, hr⟩
  case Sha3_256 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 32#usize _ _ message _ rfl (by decide)
      (hsha3 _ Keccak.Spec.Bytes.sha3_256 _ (keccak_kmac.Sponge.sha3_256_spec message)))
      fun r hr => ⟨_, rfl, by decide, hr⟩
  case Sha3_384 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 48#usize _ _ message _ rfl (by decide)
      (hsha3 _ Keccak.Spec.Bytes.sha3_384 _ (keccak_kmac.Sponge.sha3_384_spec message)))
      fun r hr => ⟨_, rfl, by decide, hr⟩
  case Sha3_512 =>
    simp only [bind_ok]
    exact WP.spec_mono (copy_digest 64#usize _ _ message _ rfl (by decide)
      (hsha3 _ Keccak.Spec.Bytes.sha3_512 _ (keccak_kmac.Sponge.sha3_512_spec message)))
      fun r hr => ⟨_, rfl, by decide, hr⟩
  case Shake128 =>
    simp only [bind_ok]
    exact WP.spec_mono (xof_digest 32#usize _ _ message (fun L => SHAKE128 (bytesOf message.val) L)
      (by decide) (hshake _ _ (fun L => (shake128_xof message.val L).1)
        (keccak_kmac.Sponge.shake128_spec message))) fun r hr => ⟨_, rfl, by decide, hr⟩
  case Shake256 =>
    simp only [bind_ok]
    exact WP.spec_mono (xof_digest 64#usize _ _ message (fun L => SHAKE256 (bytesOf message.val) L)
      (by decide) (hshake _ _ (fun L => (shake256_xof message.val L).1)
        (keccak_kmac.Sponge.shake256_spec message))) fun r hr => ⟨_, rfl, by decide, hr⟩

end MlDsaVerify
