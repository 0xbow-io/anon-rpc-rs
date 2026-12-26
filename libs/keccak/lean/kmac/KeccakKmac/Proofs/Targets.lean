/-
The whole crate on the other targets: x86_64, wasm32 with `simd128`, and Android's armv7 and i686.

Only the permutations have a `#[cfg]`. On each target the one-, two- and four-state permutations
are FIPS 202's Keccak-p[1600, 24] on each state (`Avx2.lean`, `Wasm.lean`, and the portable
permutation below), and so are the host's, whichever backend the host's CPU check picks, so each
is equal to the host's as a function (`permute.host_eq`, `permute_x2.host_eq`,
`permute_x4.host_eq`). The node path's `lanes_0_to_3` leaves a state behind that differs from the
host's SHA-3 instructions' one, but `keccak256_64` wipes that state unread, so `keccak256_64`
equals the host's (`keccak256_64.host_eq`). sha2-hmac's `carry` (`Sha2Hmac.Carry`) then proves
every other function of each target equal to the host's, the sponges and every FIPS 202 and
SP 800-185 function among them, so each of the host's theorems holds of the target's code after
one rewrite.
-/
import KeccakKmac.Proofs.Wasm
import KeccakKmac.Proofs.Multi
import KeccakKmac.Proofs.Keccak256
import KeccakKmac.Proofs.Sp800185
import KeccakKmac.Armv7.Funs
import KeccakKmac.I686.Funs
import Sha2Hmac.Carry

open Aeneas Aeneas.Std Result

namespace keccak_kmac.Targets

/-- The host's `permute`, whichever backend its CPU check picks. -/
theorem host_permute (s : Array U64 25#usize) :
    keccak_kmac.permutation.permute s = ok (x86.P s) :=
  Spec.permute_spec s

/-- The host's `permute_x2`. -/
theorem host_permute_x2 (a b : Array U64 25#usize) :
    keccak_kmac.x2.permute_x2 a b = ok (x86.P a, x86.P b) := by
  rw [← Multi.keccak_f1600_x2_permute, Spec.keccak_f1600_x2_spec]

/-- The host's `permute_x4`. -/
theorem host_permute_x4 (X : Neon.States) : keccak_kmac.x4.permute_x4 X = ok (Multi.perm4 X) := by
  rw [← Multi.keccak_f1600_x4_permute, Multi.keccak_f1600_x4_eq]

/-- Four states, each permuted, are `perm4` of the four. -/
theorem perm4_of {r X : Neon.States} (hk : ∀ k, k < 4 → r.val[k]! = x86.P X.val[k]!) :
    r = Multi.perm4 X :=
  Neon.arr4_ext _ _ fun k h => by rw [hk k h, Multi.perm4_get X k h]; rfl

end keccak_kmac.Targets

set_option hygiene false in
/-- In a target's namespace whose `permute` is the portable permutation: `permute` is the host's. -/
macro "carry_permute" : command => `(
  theorem p1600_24 (s : Array U64 25#usize) :
      permutation.keccak_p1600 s permutation.KECCAK_F1600_ROUNDS = ok (keccak_kmac.x86.P s) := by
    rw [show permutation.KECCAK_F1600_ROUNDS = keccak_kmac.permutation.KECCAK_F1600_ROUNDS by
      unfold permutation.KECCAK_F1600_ROUNDS keccak_kmac.permutation.KECCAK_F1600_ROUNDS; rfl]
    exact keccak_kmac.Spec.keccak_p1600_24_spec s
  theorem permutation.permute.host_eq :
      @permutation.permute = @keccak_kmac.permutation.permute := by
    funext s
    rw [keccak_kmac.Targets.host_permute]
    unfold permutation.permute
    exact p1600_24 s)

set_option hygiene false in
/-- In a target's namespace, after the permutations' `host_eq` and `lanes_0_to_3_eq`: the node path
is the host's, and so is every other function but `lanes_0_to_3`. -/
macro "carry_keccak" : command => `(
  carry_def node.padded_block from keccak_kmac
  carry_def node.digest_bytes from keccak_kmac
  theorem node.keccak256_64.host_eq : @node.keccak256_64 = @keccak_kmac.node.keccak256_64 := by
    funext B
    rw [keccak_kmac.Sponge.node64_eq]
    unfold node.keccak256_64
    rw [node.padded_block.host_eq, node.digest_bytes.host_eq]
    simp only [keccak_kmac.padded_block_eq, bind_ok, _root_.wipe.wipe, _root_.wipe.wipe_digest,
      keccak_kmac.bind_ok_eq, Std.bind_assoc]
    have h := lanes_0_to_3_eq (keccak_kmac.paddedState B) keccak_kmac.node.digest_bytes
    simp only [bind_tc_eq] at h
    calc _ = (do
          let r ← node.lanes_0_to_3 (keccak_kmac.paddedState B)
          keccak_kmac.node.digest_bytes r.1) := by
          congr 1
      _ = _ := by
          rw [h, keccak_kmac.Spec.portable_spec, bind_ok, keccak_kmac.digest_bytes_eq]
  carry from keccak_kmac except node.lanes_0_to_3)

set_option hygiene false in
/-- In a target's namespace whose node rounds are the scalar ones: they return lanes 0 to 3 of the
portable Keccak-f[1600] (`keccak_kmac.lanes_0_to_3_eq`). -/
macro "scalar_lanes" : command => `(
  theorem lanes_0_to_3_eq {γ : Type} (s : Array U64 25#usize)
      (g : Array U64 4#usize → Result γ) :
      (do let r ← node.lanes_0_to_3 s; g r.1)
        = (do
          let t ← keccak_kmac.permutation.keccak_f1600_portable s
          g (Array.make 4#usize [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!])) := by
    simp only [node.lanes_0_to_3]
    exact keccak_kmac.lanes_0_to_3_eq s g)

set_option hygiene false in
/-- In a target's namespace whose two- and four-state permutations run the portable permutation on
each state: both are the host's. The loop over four states is x86_64's without AVX2. -/
macro "portable_multi" : command => `(
  theorem x2.permute_x2.host_eq : @x2.permute_x2 = @keccak_kmac.x2.permute_x2 := by
    funext a b
    rw [keccak_kmac.Targets.host_permute_x2]
    simp only [x2.permute_x2, p1600_24, bind_ok]
  theorem x4.permute_x4_loop_eq : @x4.permute_x4_loop = @keccak_kmac.x86.x4.permute_x4_loop := by
    have hr :
        permutation.KECCAK_F1600_ROUNDS = keccak_kmac.x86.permutation.KECCAK_F1600_ROUNDS := by
      unfold permutation.KECCAK_F1600_ROUNDS keccak_kmac.x86.permutation.KECCAK_F1600_ROUNDS; rfl
    have hb : @x4.permute_x4_loop.body = @keccak_kmac.x86.x4.permute_x4_loop.body := by
      funext X i
      unfold x4.permute_x4_loop.body keccak_kmac.x86.x4.permute_x4_loop.body
      rw [hr]
    funext X i
    unfold x4.permute_x4_loop keccak_kmac.x86.x4.permute_x4_loop
    rw [hb]
  theorem x4.permute_x4.host_eq : @x4.permute_x4 = @keccak_kmac.x4.permute_x4 := by
    funext X
    rw [keccak_kmac.Targets.host_permute_x4]
    obtain ⟨R, hR, hk⟩ := keccak_kmac.x86.x4_loop_spec X
    simp only [x4.permute_x4, x4.permute_x4_loop_eq, hR, keccak_kmac.Targets.perm4_of hk])

set_option hygiene false in
/-- In a target's namespace, after `carry_keccak`: FIPS 202's and SP 800-185's one-call functions
meet the specification on the target, as on the host. -/
macro "restate_specs" : command => `(
  theorem sha3_224_spec (data : Slice U8) :
      fips202.sha3_224 data = ok (keccak_kmac.Sponge.arrOf
        (Keccak.Spec.Bytes.sha3_224 (keccak_kmac.Sponge.bytesOf data)).data.toList 28#usize
        (by rw [Keccak.SpongeBytes.sha3_224_hash, keccak_kmac.Sponge.hash_len 144 (by decide)]
            rfl)) := by
    rw [fips202.sha3_224.host_eq]
    exact keccak_kmac.Sponge.sha3_224_spec data
  theorem sha3_256_spec (data : Slice U8) :
      fips202.sha3_256 data = ok (keccak_kmac.Sponge.arrOf
        (Keccak.Spec.Bytes.sha3_256 (keccak_kmac.Sponge.bytesOf data)).data.toList 32#usize
        (by rw [Keccak.SpongeBytes.sha3_256_hash, keccak_kmac.Sponge.hash_len 136 (by decide)]
            rfl)) := by
    rw [fips202.sha3_256.host_eq]
    exact keccak_kmac.Sponge.sha3_256_spec data
  theorem sha3_384_spec (data : Slice U8) :
      fips202.sha3_384 data = ok (keccak_kmac.Sponge.arrOf
        (Keccak.Spec.Bytes.sha3_384 (keccak_kmac.Sponge.bytesOf data)).data.toList 48#usize
        (by rw [Keccak.SpongeBytes.sha3_384_hash, keccak_kmac.Sponge.hash_len 104 (by decide)]
            rfl)) := by
    rw [fips202.sha3_384.host_eq]
    exact keccak_kmac.Sponge.sha3_384_spec data
  theorem sha3_512_spec (data : Slice U8) :
      fips202.sha3_512 data = ok (keccak_kmac.Sponge.arrOf
        (Keccak.Spec.Bytes.sha3_512 (keccak_kmac.Sponge.bytesOf data)).data.toList 64#usize
        (by rw [Keccak.SpongeBytes.sha3_512_hash, keccak_kmac.Sponge.hash_len 72 (by decide)]
            rfl)) := by
    rw [fips202.sha3_512.host_eq]
    exact keccak_kmac.Sponge.sha3_512_spec data
  theorem keccak256_spec (data : Slice U8) :
      fips202.keccak256 data = ok (keccak_kmac.Sponge.arrOf
        (Keccak.Spec.Bytes.keccak256 (keccak_kmac.Sponge.bytesOf data)).data.toList 32#usize
        (by rw [Keccak.SpongeBytes.keccak256_hash, keccak_kmac.Sponge.hash_len 136 (by decide)]
            rfl)) := by
    rw [fips202.keccak256.host_eq]
    exact keccak_kmac.Sponge.keccak256_all data
  theorem shake128_spec (data out : Slice U8) :
      ∃ out', fips202.shake128 data out = ok out' ∧
        out'.val.map keccak_kmac.Sponge.b8 = (Keccak.Spec.Bytes.shake128
          (keccak_kmac.Sponge.bytesOf data) out.val.length).data.toList := by
    rw [fips202.shake128.host_eq]
    exact keccak_kmac.Sponge.shake128_spec data out
  theorem shake256_spec (data out : Slice U8) :
      ∃ out', fips202.shake256 data out = ok out' ∧
        out'.val.map keccak_kmac.Sponge.b8 = (Keccak.Spec.Bytes.shake256
          (keccak_kmac.Sponge.bytesOf data) out.val.length).data.toList := by
    rw [fips202.shake256.host_eq]
    exact keccak_kmac.Sponge.shake256_spec data out
  theorem cshake128_spec (data N S out : Slice U8) :
      ∃ out', sp800_185.cshake128 data N S out = ok out' ∧
        out'.val.map keccak_kmac.Sponge.b8 = (Keccak.Spec.Bytes.cshake128
          (keccak_kmac.Sponge.bytesOf data) out.val.length (keccak_kmac.Sponge.bytesOf N)
          (keccak_kmac.Sponge.bytesOf S)).data.toList := by
    rw [sp800_185.cshake128.host_eq]
    exact keccak_kmac.Sp800185.cshake128_spec data N S out
  theorem cshake256_spec (data N S out : Slice U8) :
      ∃ out', sp800_185.cshake256 data N S out = ok out' ∧
        out'.val.map keccak_kmac.Sponge.b8 = (Keccak.Spec.Bytes.cshake256
          (keccak_kmac.Sponge.bytesOf data) out.val.length (keccak_kmac.Sponge.bytesOf N)
          (keccak_kmac.Sponge.bytesOf S)).data.toList := by
    rw [sp800_185.cshake256.host_eq]
    exact keccak_kmac.Sp800185.cshake256_spec data N S out
  theorem kmac128_spec (key data cust out : Slice U8) :
      ∃ out', sp800_185.kmac128 key data cust out = ok out' ∧
        out'.val.map keccak_kmac.Sponge.b8 = (Keccak.Spec.Bytes.kmac128
          (keccak_kmac.Sponge.bytesOf key) (keccak_kmac.Sponge.bytesOf data) out.val.length
          (keccak_kmac.Sponge.bytesOf cust)).data.toList := by
    rw [sp800_185.kmac128.host_eq]
    exact keccak_kmac.Sp800185.kmac128_spec key data cust out
  theorem kmac256_spec (key data cust out : Slice U8) :
      ∃ out', sp800_185.kmac256 key data cust out = ok out' ∧
        out'.val.map keccak_kmac.Sponge.b8 = (Keccak.Spec.Bytes.kmac256
          (keccak_kmac.Sponge.bytesOf key) (keccak_kmac.Sponge.bytesOf data) out.val.length
          (keccak_kmac.Sponge.bytesOf cust)).data.toList := by
    rw [sp800_185.kmac256.host_eq]
    exact keccak_kmac.Sp800185.kmac256_spec key data cust out
  theorem kmacxof128_spec (key data cust out : Slice U8) :
      ∃ out', sp800_185.kmacxof128 key data cust out = ok out' ∧
        out'.val.map keccak_kmac.Sponge.b8 = (Keccak.Spec.Bytes.kmacxof128
          (keccak_kmac.Sponge.bytesOf key) (keccak_kmac.Sponge.bytesOf data) out.val.length
          (keccak_kmac.Sponge.bytesOf cust)).data.toList := by
    rw [sp800_185.kmacxof128.host_eq]
    exact keccak_kmac.Sp800185.kmacxof128_spec key data cust out
  theorem kmacxof256_spec (key data cust out : Slice U8) :
      ∃ out', sp800_185.kmacxof256 key data cust out = ok out' ∧
        out'.val.map keccak_kmac.Sponge.b8 = (Keccak.Spec.Bytes.kmacxof256
          (keccak_kmac.Sponge.bytesOf key) (keccak_kmac.Sponge.bytesOf data) out.val.length
          (keccak_kmac.Sponge.bytesOf cust)).data.toList := by
    rw [sp800_185.kmacxof256.host_eq]
    exact keccak_kmac.Sp800185.kmacxof256_spec key data cust out)

namespace keccak_kmac.x86

carry_permute

theorem x2.permute_x2.host_eq : @x2.permute_x2 = @keccak_kmac.x2.permute_x2 := by
  funext a b
  rw [keccak_kmac.Targets.host_permute_x2]
  simp only [x2.permute_x2, p1600_spec, bind_ok]

theorem x4.permute_x4.host_eq : @x4.permute_x4 = @keccak_kmac.x4.permute_x4 := by
  funext X
  rw [keccak_kmac.Targets.host_permute_x4]
  have e : x4.keccak_f1600_x4 X = x4.permute_x4 X := by
    simp only [x4.keccak_f1600_x4, keccak_kmac.wipe.wipe_x4_frames, bind_ok, Std.bind_pure]
  obtain ⟨r, hr, hk⟩ := keccak_f1600_x4_spec X
  rw [← e, hr, keccak_kmac.Targets.perm4_of hk]

carry_keccak

restate_specs

end keccak_kmac.x86

namespace keccak_kmac.wasm32

carry_permute

theorem x2.permute_x2.host_eq : @x2.permute_x2 = @keccak_kmac.x2.permute_x2 := by
  funext a b
  rw [keccak_kmac.Targets.host_permute_x2]
  have e : x2.keccak_f1600_x2 a b = x2.permute_x2 a b := by
    unfold x2.keccak_f1600_x2
    simp only [keccak_kmac.wipe.wipe_frames, bind_ok]
    conv => rhs; rw [← Std.bind_pure (x2.permute_x2 a b)]
    congr 1
  rw [← e, keccak_f1600_x2_spec]

theorem x4.permute_x4.host_eq : @x4.permute_x4 = @keccak_kmac.x4.permute_x4 := by
  funext X
  rw [keccak_kmac.Targets.host_permute_x4]
  have e : x4.keccak_f1600_x4 X = x4.permute_x4 X := by
    simp only [x4.keccak_f1600_x4, keccak_kmac.wipe.wipe_x4_frames, bind_ok, Std.bind_pure]
  obtain ⟨r, hr, hk⟩ := keccak_f1600_x4_spec X
  rw [← e, hr, keccak_kmac.Targets.perm4_of hk]

carry_keccak

restate_specs

end keccak_kmac.wasm32

namespace keccak_kmac.armv7

carry_permute

portable_multi

scalar_lanes

carry_keccak

restate_specs

end keccak_kmac.armv7

namespace keccak_kmac.i686

carry_permute

portable_multi

scalar_lanes

carry_keccak

restate_specs

end keccak_kmac.i686
