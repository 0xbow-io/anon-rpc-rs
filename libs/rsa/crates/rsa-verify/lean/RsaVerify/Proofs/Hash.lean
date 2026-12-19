/-
`src/hash_id.rs`: `HashId`'s lengths, limits and DigestInfo prefixes are RFC 8017's, and the
`Hashes` the crate provides, `Sha2`, computes the SHA-2 library's specification of each hash it
supports. The verification proofs take any provider with those two properties (`Lawful`).
-/
import RsaVerify.Proofs.Basic

open Aeneas Aeneas.Std Result
open rsa_verify
open Sha2Hmac (w8)

namespace RsaVerify

/-- The specification's hash for a Rust `HashId`. -/
def idS : hash_id.HashId → Rsa.Spec.HashId
  | .Sha1 => .sha1
  | .Sha224 => .sha224
  | .Sha256 => .sha256
  | .Sha384 => .sha384
  | .Sha512 => .sha512
  | .Sha512_224 => .sha512_224
  | .Sha512_256 => .sha512_256

/-- `hLen` by identifier, SHA-1 included. -/
def outLen : Rsa.Spec.HashId → Nat
  | .sha1 => 20
  | .sha224 => 28
  | .sha256 => 32
  | .sha384 => 48
  | .sha512 => 64
  | .sha512_224 => 28
  | .sha512_256 => 32

theorem outLen_bounds (i : Rsa.Spec.HashId) : 0 < outLen i ∧ outLen i ≤ 64 := by
  cases i <;> decide

theorem output_len_spec (id : hash_id.HashId) :
    hash_id.HashId.output_len id ⦃ n => n.val = outLen (idS id) ⦄ := by
  cases id <;> simp [hash_id.HashId.output_len, idS, outLen]

theorem digest_info_prefix_spec (id : hash_id.HashId) :
    hash_id.HashId.digest_info_prefix id ⦃ p =>
      oct p.val = (idS id).digestInfoPrefix ∧ p.length ≤ 19 ⦄ := by
  cases id <;>
  · simp only [hash_id.HashId.digest_info_prefix, WP.spec_ok, hash_id.SHA1_PREFIX,
      hash_id.SHA224_PREFIX, hash_id.SHA256_PREFIX, hash_id.SHA384_PREFIX, hash_id.SHA512_PREFIX,
      hash_id.SHA512_224_PREFIX, hash_id.SHA512_256_PREFIX]
    exact ⟨by decide, by decide⟩

theorem too_long_spec (id : hash_id.HashId) (len : Std.Usize) :
    hash_id.HashId.too_long id len ⦃ b => b = decide (len.val > (idS id).maxOctets) ⦄ := by
  have hc : (UScalar.cast .U128 len).val = len.val := by
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hm : hash_id.HashId.max_octets id ⦃ m => m.val = (idS id).maxOctets ⦄ := by
    unfold hash_id.HashId.max_octets
    cases id <;>
    · simp only
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      rw [hj, hi]
      simp [idS, Rsa.Spec.HashId.maxOctets, Nat.shiftLeft_eq, U128.size, U128.numBits]
  unfold hash_id.HashId.too_long
  simp only [lift, bind_ok]
  step with hm as ⟨m, hm⟩
  simp only [gt_iff_lt, UScalar.lt_equiv, hc, hm]

/-- A `Hashes` provider computes the hash functions `hashOf` gives. -/
structure Lawful {H : Type} (inst : hash_id.Hashes H) (hashes : H)
    (hashOf : Rsa.Spec.HashId → Option Rsa.Spec.Hash) : Prop where
  supports : ∀ id, inst.supports hashes id = ok (hashOf (idS id)).isSome
  id_eq : ∀ i h, hashOf i = some h → h.id = i
  hLen : ∀ i h, hashOf i = some h → h.fn.L = outLen i
  size : ∀ i h, hashOf i = some h → ∀ M, (h.fn.hash M).size = h.fn.L
  digest : ∀ id h, hashOf (idS id) = some h → ∀ (parts : Array (Slice Std.U8) 3#usize)
    (p0 p1 p2 out : Slice Std.U8), parts.val = [p0, p1, p2] → out.length = outLen (idS id) →
    p0.length + p1.length + p2.length < 2 ^ 64 →
    inst.digest hashes id parts out ⦃ r =>
      oct r.val = h.fn.hash (oct (p0.val ++ p1.val ++ p2.val)) ⦄

/-! ## `Sha2` -/

/-- The Rust `digest_with!`: `new`, one `update` per part, `finalize`, and a copy into `out`. -/
def runDigest {St : Type} {n : Std.Usize} (new : Result St)
    (update : St → Slice Std.U8 → Result St) (finalize : St → Result (Array Std.U8 n))
    (parts : Array (Slice Std.U8) 3#usize) (out : Slice Std.U8) : Result (Slice Std.U8) := do
  let hasher ← new
  let s ← Array.index_usize parts 0#usize
  let hasher1 ← update hasher s
  let s1 ← Array.index_usize parts 1#usize
  let hasher2 ← update hasher1 s1
  let s2 ← Array.index_usize parts 2#usize
  let hasher3 ← update hasher2 s2
  let a ← finalize hasher3
  let s3 ← lift (Array.to_slice a)
  core.slice.Slice.copy_from_slice core.marker.CopyU8 out s3

/-- `runDigest` hashes the parts' concatenation, for any hasher with the
sha2-hmac crate's proved interface. -/
theorem digest_with {St : Type} {n : Std.Usize} (new : Result St)
    (update : St → Slice Std.U8 → Result St) (finalize : St → Result (Array Std.U8 n))
    (A : List Std.U8 → St → Prop) (f : ByteArray → ByteArray)
    (hnew : new ⦃ h => A [] h ⦄)
    (hup : ∀ m h (d : Slice Std.U8), A m h → m.length + d.length < 2 ^ 64 →
      update h d ⦃ h' => A (m ++ d.val) h' ⦄)
    (hfin : ∀ m h, A m h → m.length < 2 ^ 64 → finalize h ⦃ r => oct r.val = f (oct m) ⦄)
    (parts : Array (Slice Std.U8) 3#usize) (p0 p1 p2 out : Slice Std.U8)
    (hparts : parts.val = [p0, p1, p2]) (hout : out.length = n.val)
    (hlen : p0.length + p1.length + p2.length < 2 ^ 64) :
    runDigest new update finalize parts out ⦃ r =>
        oct r.val = f (oct (p0.val ++ p1.val ++ p2.val)) ⦄ := by
  have get0 : Array.index_usize parts 0#usize = ok p0 := by simp [Array.index_usize, hparts]
  have get1 : Array.index_usize parts 1#usize = ok p1 := by simp [Array.index_usize, hparts]
  have get2 : Array.index_usize parts 2#usize = ok p2 := by simp [Array.index_usize, hparts]
  unfold runDigest
  simp only [get0, get1, get2, bind_ok]
  simp only [Slice.length] at hlen
  step with hnew as ⟨h0, a0⟩
  step with hup [] h0 p0 a0 (by simp only [List.length_nil, Slice.length]; omega) as ⟨h1, a1⟩
  step with hup _ h1 p1 a1 (by simp at hlen ⊢; omega) as ⟨h2, a2⟩
  step with hup _ h2 p2 a2 (by simp at hlen ⊢; omega) as ⟨h3, a3⟩
  step with hfin _ _ a3 (by simp at hlen ⊢; omega) as ⟨a, ha⟩
  have hal : a.val.length = n.val := a.property
  step as ⟨s3, hs3⟩
  step as ⟨r, hr⟩
  rw [hr, hs3, Array.val_to_slice, ha]
  simp

theorem sha224_digest (parts : Array (Slice Std.U8) 3#usize) (p0 p1 p2 out : Slice Std.U8)
    (hp : parts.val = [p0, p1, p2]) (hout : out.length = 224 / 8)
    (hlen : p0.length + p1.length + p2.length < 2 ^ 64) :
    runDigest sha2_hmac.sha256.Sha224.new sha2_hmac.sha256.Sha224.update
      sha2_hmac.sha256.Sha224.finalize parts out ⦃ r =>
        oct r.val = Sha2.Spec.Bytes.sha224 (oct (p0.val ++ p1.val ++ p2.val)) ⦄ :=
  digest_with (St := sha2_hmac.sha256.Sha224) sha2_hmac.sha256.Sha224.new sha2_hmac.sha256.Sha224.update
    sha2_hmac.sha256.Sha224.finalize
    (fun m h => Sha2Hmac.C256.Abs Sha2.Spec.Sha256.H0_224 m h.engine) Sha2.Spec.Bytes.sha224
    Sha2Hmac.C256.sha224_new_spec (Sha2Hmac.C256.sha224_update_spec _)
    Sha2Hmac.C256.sha224_finalize_spec parts p0 p1 p2 out hp hout hlen

theorem sha256_digest (parts : Array (Slice Std.U8) 3#usize) (p0 p1 p2 out : Slice Std.U8)
    (hp : parts.val = [p0, p1, p2]) (hout : out.length = 256 / 8)
    (hlen : p0.length + p1.length + p2.length < 2 ^ 64) :
    runDigest sha2_hmac.sha256.Sha256.new sha2_hmac.sha256.Sha256.update
      sha2_hmac.sha256.Sha256.finalize parts out ⦃ r =>
        oct r.val = Sha2.Spec.Bytes.sha256 (oct (p0.val ++ p1.val ++ p2.val)) ⦄ :=
  digest_with (St := sha2_hmac.sha256.Sha256) sha2_hmac.sha256.Sha256.new sha2_hmac.sha256.Sha256.update
    sha2_hmac.sha256.Sha256.finalize
    (fun m h => Sha2Hmac.C256.Abs Sha2.Spec.Sha256.H0_256 m h.engine) Sha2.Spec.Bytes.sha256
    Sha2Hmac.C256.sha256_new_spec (Sha2Hmac.C256.sha256_update_spec _)
    Sha2Hmac.C256.sha256_finalize_spec parts p0 p1 p2 out hp hout hlen

theorem sha384_digest (parts : Array (Slice Std.U8) 3#usize) (p0 p1 p2 out : Slice Std.U8)
    (hp : parts.val = [p0, p1, p2]) (hout : out.length = 384 / 8)
    (hlen : p0.length + p1.length + p2.length < 2 ^ 64) :
    runDigest sha2_hmac.sha512.Sha384.new sha2_hmac.sha512.Sha384.update
      sha2_hmac.sha512.Sha384.finalize parts out ⦃ r =>
        oct r.val = Sha2.Spec.Bytes.sha384 (oct (p0.val ++ p1.val ++ p2.val)) ⦄ :=
  digest_with (St := sha2_hmac.sha512.Sha384) sha2_hmac.sha512.Sha384.new sha2_hmac.sha512.Sha384.update
    sha2_hmac.sha512.Sha384.finalize
    (fun m h => Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_384 m h.engine) Sha2.Spec.Bytes.sha384
    Sha2Hmac.C512.sha384_new_spec (Sha2Hmac.C512.sha384_update_spec _)
    Sha2Hmac.C512.sha384_finalize_spec parts p0 p1 p2 out hp hout hlen

theorem sha512_digest (parts : Array (Slice Std.U8) 3#usize) (p0 p1 p2 out : Slice Std.U8)
    (hp : parts.val = [p0, p1, p2]) (hout : out.length = 512 / 8)
    (hlen : p0.length + p1.length + p2.length < 2 ^ 64) :
    runDigest sha2_hmac.sha512.Sha512.new sha2_hmac.sha512.Sha512.update
      sha2_hmac.sha512.Sha512.finalize parts out ⦃ r =>
        oct r.val = Sha2.Spec.Bytes.sha512 (oct (p0.val ++ p1.val ++ p2.val)) ⦄ :=
  digest_with (St := sha2_hmac.sha512.Sha512) sha2_hmac.sha512.Sha512.new sha2_hmac.sha512.Sha512.update
    sha2_hmac.sha512.Sha512.finalize
    (fun m h => Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_512 m h.engine) Sha2.Spec.Bytes.sha512
    Sha2Hmac.C512.sha512_new_spec (Sha2Hmac.C512.sha512_update_spec _)
    Sha2Hmac.C512.sha512_finalize_spec parts p0 p1 p2 out hp hout hlen

theorem sha512_224_digest (parts : Array (Slice Std.U8) 3#usize) (p0 p1 p2 out : Slice Std.U8)
    (hp : parts.val = [p0, p1, p2]) (hout : out.length = 224 / 8)
    (hlen : p0.length + p1.length + p2.length < 2 ^ 64) :
    runDigest sha2_hmac.sha512.Sha512_224.new sha2_hmac.sha512.Sha512_224.update
      sha2_hmac.sha512.Sha512_224.finalize parts out ⦃ r =>
        oct r.val = Sha2.Spec.Bytes.sha512_224 (oct (p0.val ++ p1.val ++ p2.val)) ⦄ :=
  digest_with (St := sha2_hmac.sha512.Sha512_224) sha2_hmac.sha512.Sha512_224.new sha2_hmac.sha512.Sha512_224.update
    sha2_hmac.sha512.Sha512_224.finalize
    (fun m h => Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_512_224 m h.engine) Sha2.Spec.Bytes.sha512_224
    Sha2Hmac.C512.sha512_224_new_spec (Sha2Hmac.C512.sha512_224_update_spec _)
    Sha2Hmac.C512.sha512_224_finalize_spec parts p0 p1 p2 out hp hout hlen

theorem sha512_256_digest (parts : Array (Slice Std.U8) 3#usize) (p0 p1 p2 out : Slice Std.U8)
    (hp : parts.val = [p0, p1, p2]) (hout : out.length = 256 / 8)
    (hlen : p0.length + p1.length + p2.length < 2 ^ 64) :
    runDigest sha2_hmac.sha512.Sha512_256.new sha2_hmac.sha512.Sha512_256.update
      sha2_hmac.sha512.Sha512_256.finalize parts out ⦃ r =>
        oct r.val = Sha2.Spec.Bytes.sha512_256 (oct (p0.val ++ p1.val ++ p2.val)) ⦄ :=
  digest_with (St := sha2_hmac.sha512.Sha512_256) sha2_hmac.sha512.Sha512_256.new sha2_hmac.sha512.Sha512_256.update
    sha2_hmac.sha512.Sha512_256.finalize
    (fun m h => Sha2Hmac.C512.Abs Sha2.Spec.Sha512.H0_512_256 m h.engine) Sha2.Spec.Bytes.sha512_256
    Sha2Hmac.C512.sha512_256_new_spec (Sha2Hmac.C512.sha512_256_update_spec _)
    Sha2Hmac.C512.sha512_256_finalize_spec parts p0 p1 p2 out hp hout hlen

/-- `Sha2` computes the SHA-2 library's hashes, every one RFC 8017 lists but SHA-1. -/
theorem sha2_lawful (self : hash_id.Sha2) :
    Lawful hash_id.Sha2.Insts.Rsa_verifyHash_idHashes self Rsa.Spec.HashId.hash? where
  supports id := by
    change hash_id.Sha2.Insts.Rsa_verifyHash_idHashes.supports self id = _
    cases id <;> simp [hash_id.Sha2.Insts.Rsa_verifyHash_idHashes.supports, idS,
      Rsa.Spec.HashId.hash?]
  id_eq i h := by
    cases i <;> simp [Rsa.Spec.HashId.hash?] <;> rintro rfl <;> rfl
  hLen i h := by
    cases i <;> simp [Rsa.Spec.HashId.hash?] <;> rintro rfl <;> rfl
  size i h := by
    have e (M : ByteArray) : M = Sha2Hmac.Model.bytes M.data.toList := by
      apply ByteArray.ext; simp [Sha2Hmac.Model.bytes]
    cases i <;> simp only [Rsa.Spec.HashId.hash?, Option.some.injEq, reduceCtorEq,
      false_imp_iff] <;> rintro rfl M <;> rw [e M]
    · change (Sha2.Spec.Bytes.sha224 _).size = 28
      rw [Sha2Hmac.SpecBytes.sha224_eq]; simp [Sha2Hmac.Model.bytes, ByteArray.size, Sha2Hmac.C256.digest32_len]
    · change (Sha2.Spec.Bytes.sha256 _).size = 32
      rw [Sha2Hmac.SpecBytes.sha256_eq]; simp [Sha2Hmac.Model.bytes, ByteArray.size, Sha2Hmac.C256.digest32_len]
    · change (Sha2.Spec.Bytes.sha384 _).size = 48
      rw [Sha2Hmac.SpecBytes.sha384_eq]; simp [Sha2Hmac.Model.bytes, ByteArray.size, Sha2Hmac.C512.digest64_len]
    · change (Sha2.Spec.Bytes.sha512 _).size = 64
      rw [Sha2Hmac.SpecBytes.sha512_eq]; simp [Sha2Hmac.Model.bytes, ByteArray.size, Sha2Hmac.C512.digest64_len]
    · change (Sha2.Spec.Bytes.sha512_224 _).size = 28
      rw [Sha2Hmac.SpecBytes.sha512_224_eq]; simp [Sha2Hmac.Model.bytes, ByteArray.size, Sha2Hmac.C512.digest64_len]
    · change (Sha2.Spec.Bytes.sha512_256 _).size = 32
      rw [Sha2Hmac.SpecBytes.sha512_256_eq]; simp [Sha2Hmac.Model.bytes, ByteArray.size, Sha2Hmac.C512.digest64_len]
  digest id h hh parts p0 p1 p2 out hp hout hlen := by
    have hsup : hash_id.Sha2.Insts.Rsa_verifyHash_idHashes.supports self id = ok true := by
      cases id <;> first
        | simp [hash_id.Sha2.Insts.Rsa_verifyHash_idHashes.supports]; done
        | simp [idS, Rsa.Spec.HashId.hash?] at hh
    have hol : ∃ n, hash_id.HashId.output_len id = ok n ∧ Slice.len out = n := by
      obtain ⟨n, hn, e⟩ := eq_ok_of_spec (output_len_spec id)
      exact ⟨n, hn, UScalar.eq_of_val_eq (by rw [e, ← hout]; simp)⟩
    obtain ⟨n, hn, hno⟩ := hol
    change hash_id.Sha2.Insts.Rsa_verifyHash_idHashes.digest self id parts out ⦃ r => _ ⦄
    unfold hash_id.Sha2.Insts.Rsa_verifyHash_idHashes.digest
    rw [hsup]
    simp only [bind_ok, hn, hno, massert, ite_true]
    clear hsup hn hno
    cases id <;> simp only [idS, Rsa.Spec.HashId.hash?, Option.some.injEq, reduceCtorEq] at hh
    · subst hh
      exact sha224_digest parts p0 p1 p2 out hp hout hlen
    · subst hh
      exact sha256_digest parts p0 p1 p2 out hp hout hlen
    · subst hh
      exact sha384_digest parts p0 p1 p2 out hp hout hlen
    · subst hh
      exact sha512_digest parts p0 p1 p2 out hp hout hlen
    · subst hh
      exact sha512_224_digest parts p0 p1 p2 out hp hout hlen
    · subst hh
      exact sha512_256_digest parts p0 p1 p2 out hp hout hlen

end RsaVerify
