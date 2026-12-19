import Sha2Hmac.Carry
import Sha2Hmac.Proofs.Inst256
import Sha2Hmac.Proofs.Inst512
import Sha2Hmac.Proofs.Total256
import Sha2Hmac.Proofs.Total512

/-!
# The functions a target compiles differently

The x86_64 and wasm32 builds differ from the host's in the same functions, so one command in each
target's namespace proves their equalities with the host's. `carry_portable` covers `Ch`, the round
constants and, through them, the portable compressions. `carry_pairs` runs once the target's
compressions are proved equal to the host's and adds the paired ones. `carry from sha2_hmac` then
covers the rest of the crate, where only the flags that choose the paired loops differ, and
`carry_hashes` gives each hash's trait instance, which holds the flags, the facts that the proofs of
HMAC and MGF1, and the HKDF and PBKDF2 packages, take (`HmacP.Lawful`).
-/

open Aeneas Aeneas.Std Result

namespace Sha2Hmac

/-- `Ch` as the targets other than aarch64 compute it, with one operation fewer. -/
theorem ch_forms {n : Nat} (x y z : BitVec n) : ((y ^^^ z) &&& x) ^^^ z = (x &&& y) ^^^ (~~~x &&& z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

end Sha2Hmac

set_option hygiene false in
/-- In a target's namespace: the portable compressions and what they call are the host's. -/
macro "carry_portable" : command => `(
  theorem sha256.ch.host_eq : @sha256.ch = @sha2_hmac.sha256.ch := by
    funext x y z
    simp only [sha256.ch, sha2_hmac.sha256.ch, lift, bind_ok]
    all_goals exact congrArg ok (congrArg UScalar.mk (Sha2Hmac.ch_forms x.bv y.bv z.bv))
  carry_def sha256.K from sha2_hmac
  theorem sha256.round_constants.host_eq :
      @sha256.round_constants = @sha2_hmac.sha256.round_constants := by
    simp only [sha256.round_constants, sha2_hmac.sha256.round_constants, core.hint.black_box,
      sha256.K.host_eq]
  carry_def sha256.compress_portable from sha2_hmac
  theorem sha512.ch.host_eq : @sha512.ch = @sha2_hmac.sha512.ch := by
    funext x y z
    simp only [sha512.ch, sha2_hmac.sha512.ch, lift, bind_ok]
    all_goals exact congrArg ok (congrArg UScalar.mk (Sha2Hmac.ch_forms x.bv y.bv z.bv))
  carry_def sha512.K from sha2_hmac
  theorem sha512.round_constants.host_eq :
      @sha512.round_constants = @sha2_hmac.sha512.round_constants := by
    simp only [sha512.round_constants, sha2_hmac.sha512.round_constants, core.hint.black_box,
      sha512.K.host_eq]
  carry_def sha512.compress_portable from sha2_hmac)

set_option hygiene false in
/-- In a target's namespace, after `compress.host_eq`: the compressions are the specification's, and
the paired ones are the host's. -/
macro "carry_pairs" : command => `(
  theorem sha256.compress_pair.host_eq :
      @sha256.compress_pair = @sha2_hmac.sha256.compress_pair := by
    funext sa ba sb bb
    rw [Sha2Hmac.C256.compress_pair_eq]
    simp only [sha256.compress_pair, sha256.compress.host_eq, sha256.SHA256_BLOCK_LEN.host_eq]
  theorem sha512.compress_pair.host_eq :
      @sha512.compress_pair = @sha2_hmac.sha512.compress_pair := by
    funext sa ba sb bb
    rw [Sha2Hmac.C512.compress_pair_eq]
    simp only [sha512.compress_pair, sha512.compress.host_eq, sha512.SHA512_BLOCK_LEN.host_eq]
  theorem sha256.compress_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8)
      (hn : data.length % 64 = 0) :
      sha256.compress state data ⦃ r => Sha2Hmac.C256.hv r = (Model.blocks32 (data.val.map w8)).foldl
        Sha2.Spec.Sha256.compress (Sha2Hmac.C256.hv state) ⦄ := by
    rw [sha256.compress.host_eq]
    exact Sha2Hmac.C256.compress_spec state data hn
  theorem sha512.compress_spec (state : Array Std.U64 8#usize) (data : Slice Std.U8)
      (hn : data.length % 128 = 0) :
      sha512.compress state data ⦃ r => Sha2Hmac.C512.hv r = (Model.blocks64 (data.val.map w8)).foldl
        Sha2.Spec.Sha512.compress (Sha2Hmac.C512.hv state) ⦄ := by
    rw [sha512.compress.host_eq]
    exact Sha2Hmac.C512.compress_spec state data hn)

set_option hygiene false in
/-- In a target's namespace, after `compress_words.host_eq` or what proves it: PBKDF2's loop on
words is the host's, and so is `chain_words`, which on the host takes the portable loop or the
aarch64 kernel, both of which compute it. The HMAC finish from a buffered tail is the host's
portable function, and so is `tail_tag`, which on the host takes it or the aarch64 kernel. -/
macro "carry_chain" : command => `(
  carry_def sha256.chain_words_loop from sha2_hmac
  theorem sha256.chain_words.host_eq : @sha256.chain_words = @sha2_hmac.sha256.chain_words := by
    rw [Sha2Hmac.C256.chain_words_eq]
    funext inner outer chained sum count
    simp only [sha256.chain_words, sha256.chain_words_loop.host_eq]
  carry_def sha256.tail_tag_portable from sha2_hmac
  theorem sha256.tail_tag.host_eq : @sha256.tail_tag = @sha2_hmac.sha256.tail_tag := by
    rw [Sha2Hmac.C256.tail_tag_eq]
    funext inner outer tail used bits
    simp only [sha256.tail_tag, sha256.tail_tag_portable.host_eq])

set_option hygiene false in
/-- In a target's namespace, after `carry`: the six hashes' instances are lawful, so HMAC over each
is the specification's. -/
macro "carry_hashes" : command => `(
  theorem lawful_sha256 : Sha2Hmac.HmacP.Lawful
      sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328
      Sha2.Spec.HashFunction.sha256 (fun m h => Sha2Hmac.C256.PAbs Sha2.Spec.Sha256.H0_256 m h.engine)
      (Sha2Hmac.C256.KS Sha2.Spec.Sha256.H0_256) (·.val) := by
    rw [sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.host_with,
      sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.host_with]
    exact { Sha2Hmac.C256.lawful256 with
      in_pairs := by
        first
        | exact Sha2Hmac.C256.lawful256.in_pairs
        | simp [sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available, sha256.pair_available, WP.spec_ok]
      counter_pairs := by
        simp [sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available, sha256.pair_available, WP.spec_ok] }
  theorem hmac_sha256_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
      hmac.hmac sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328 key data
        ⦃ tag => Model.bytes (tag.val.map w8) = Sha2.Spec.hmac Sha2.Spec.HashFunction.sha256
          (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ := by
    rw [hmac.hmac.host_eq]
    exact Sha2Hmac.HmacP.hmac_spec lawful_sha256 key data hd
  theorem lawful_sha224 : Sha2Hmac.HmacP.Lawful
      sha256.Sha224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU328
      Sha2.Spec.HashFunction.sha224 (fun m h => Sha2Hmac.C256.PAbs Sha2.Spec.Sha256.H0_224 m h.engine)
      (Sha2Hmac.C256.KS Sha2.Spec.Sha256.H0_224) (·.val) := by
    rw [sha256.Sha224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU328.host_with,
      sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.host_with]
    exact { Sha2Hmac.C256.lawful224 with
      in_pairs := by
        first
        | exact Sha2Hmac.C256.lawful224.in_pairs
        | simp [sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available, sha256.pair_available, WP.spec_ok]
      counter_pairs := by
        simp [sha256.Sha224.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available, sha256.pair_available, WP.spec_ok] }
  theorem hmac_sha224_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
      hmac.hmac sha256.Sha224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU328 key data
        ⦃ tag => Model.bytes (tag.val.map w8) = Sha2.Spec.hmac Sha2.Spec.HashFunction.sha224
          (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ := by
    rw [hmac.hmac.host_eq]
    exact Sha2Hmac.HmacP.hmac_spec lawful_sha224 key data hd
  theorem lawful_sha512 : Sha2Hmac.HmacP.Lawful
      sha512.Sha512.Insts.Sha2_hmacHashHashFunctionArrayU864ArrayU648
      Sha2.Spec.HashFunction.sha512 (fun m h => Sha2Hmac.C512.PAbs Sha2.Spec.Sha512.H0_512 m h.engine)
      (Sha2Hmac.C512.KS Sha2.Spec.Sha512.H0_512) (·.val) := by
    rw [sha512.Sha512.Insts.Sha2_hmacHashHashFunctionArrayU864ArrayU648.host_with,
      sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.host_with]
    exact { Sha2Hmac.C512.lawful_sha512 with
      in_pairs := by
        first
        | exact Sha2Hmac.C512.lawful_sha512.in_pairs
        | simp [sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.keys_in_pairs, sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available,
          sha512.pair_available, sha512.pair_instructions, WP.spec_ok]
      counter_pairs := by
        simp [sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.keys_in_pairs, sha512.Sha512.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available,
          sha512.pair_available, sha512.pair_instructions, WP.spec_ok] }
  theorem hmac_sha512_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
      hmac.hmac sha512.Sha512.Insts.Sha2_hmacHashHashFunctionArrayU864ArrayU648 key data
        ⦃ tag => Model.bytes (tag.val.map w8) = Sha2.Spec.hmac Sha2.Spec.HashFunction.sha512
          (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ := by
    rw [hmac.hmac.host_eq]
    exact Sha2Hmac.HmacP.hmac_spec lawful_sha512 key data hd
  theorem lawful_sha384 : Sha2Hmac.HmacP.Lawful
      sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648
      Sha2.Spec.HashFunction.sha384 (fun m h => Sha2Hmac.C512.PAbs Sha2.Spec.Sha512.H0_384 m h.engine)
      (Sha2Hmac.C512.KS Sha2.Spec.Sha512.H0_384) (·.val) := by
    rw [sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.host_with,
      sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.host_with]
    exact { Sha2Hmac.C512.lawful_sha384 with
      in_pairs := by
        first
        | exact Sha2Hmac.C512.lawful_sha384.in_pairs
        | simp [sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.keys_in_pairs, sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available,
          sha512.pair_available, sha512.pair_instructions, WP.spec_ok]
      counter_pairs := by
        simp [sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.keys_in_pairs, sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available,
          sha512.pair_available, sha512.pair_instructions, WP.spec_ok] }
  theorem hmac_sha384_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
      hmac.hmac sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648 key data
        ⦃ tag => Model.bytes (tag.val.map w8) = Sha2.Spec.hmac Sha2.Spec.HashFunction.sha384
          (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ := by
    rw [hmac.hmac.host_eq]
    exact Sha2Hmac.HmacP.hmac_spec lawful_sha384 key data hd
  theorem lawful_sha512_224 : Sha2Hmac.HmacP.Lawful
      sha512.Sha512_224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU648
      Sha2.Spec.HashFunction.sha512_224 (fun m h => Sha2Hmac.C512.PAbs Sha2.Spec.Sha512.H0_512_224 m h.engine)
      (Sha2Hmac.C512.KS Sha2.Spec.Sha512.H0_512_224) (·.val) := by
    rw [sha512.Sha512_224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU648.host_with,
      sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.host_with]
    exact { Sha2Hmac.C512.lawful_sha512_224 with
      in_pairs := by
        first
        | exact Sha2Hmac.C512.lawful_sha512_224.in_pairs
        | simp [sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.keys_in_pairs, sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available,
          sha512.pair_available, sha512.pair_instructions, WP.spec_ok]
      counter_pairs := by
        simp [sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.keys_in_pairs, sha512.Sha512_224.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available,
          sha512.pair_available, sha512.pair_instructions, WP.spec_ok] }
  theorem hmac_sha512_224_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
      hmac.hmac sha512.Sha512_224.Insts.Sha2_hmacHashHashFunctionArrayU828ArrayU648 key data
        ⦃ tag => Model.bytes (tag.val.map w8) = Sha2.Spec.hmac Sha2.Spec.HashFunction.sha512_224
          (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ := by
    rw [hmac.hmac.host_eq]
    exact Sha2Hmac.HmacP.hmac_spec lawful_sha512_224 key data hd
  theorem lawful_sha512_256 : Sha2Hmac.HmacP.Lawful
      sha512.Sha512_256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU648
      Sha2.Spec.HashFunction.sha512_256 (fun m h => Sha2Hmac.C512.PAbs Sha2.Spec.Sha512.H0_512_256 m h.engine)
      (Sha2Hmac.C512.KS Sha2.Spec.Sha512.H0_512_256) (·.val) := by
    rw [sha512.Sha512_256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU648.host_with,
      sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.host_with]
    exact { Sha2Hmac.C512.lawful_sha512_256 with
      in_pairs := by
        first
        | exact Sha2Hmac.C512.lawful_sha512_256.in_pairs
        | simp [sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.keys_in_pairs, sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available,
          sha512.pair_available, sha512.pair_instructions, WP.spec_ok]
      counter_pairs := by
        simp [sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.keys_in_pairs, sha512.Sha512_256.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available,
          sha512.pair_available, sha512.pair_instructions, WP.spec_ok] }
  theorem hmac_sha512_256_spec (key data : Slice Std.U8) (hd : data.length < 2 ^ 63) :
      hmac.hmac sha512.Sha512_256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU648 key data
        ⦃ tag => Model.bytes (tag.val.map w8) = Sha2.Spec.hmac Sha2.Spec.HashFunction.sha512_256
          (Model.bytes (key.val.map w8)) (Model.bytes (data.val.map w8)) ⦄ := by
    rw [hmac.hmac.host_eq]
    exact Sha2Hmac.HmacP.hmac_spec lawful_sha512_256 key data hd)
