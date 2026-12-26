/-
Keccak-256 of a 64-byte input, which `fips202::keccak256` sends down the node path
(`src/node.rs`): `keccak256_64_eq` in `Node.lean` proves that path equal to the portable
Keccak-f[1600] on the padded block `paddedState`, and this file proves `paddedState` the state
the byte sponge reaches after absorbing the 64 bytes and padding with Keccak's `0x01`
(`padded_toL`). With `keccak256_spec` for every other length, `keccak256_all` shows that
`fips202::keccak256` is Keccak-256 on every input.
-/
import KeccakKmac.Proofs.Sponge

open Aeneas Aeneas.Std Result
open Keccak.Lanes Keccak.SpongeBytes keccak_kmac.Spec

namespace keccak_kmac.Sponge

theorem stBit_zeroL (t : Nat) (ht : t < 1600) : stBit zeroL t = false := by
  simp only [stBit, getD_lane _ _ (show t / 64 < 25 by omega), zeroL, Vector.getElem_replicate,
    bit_zero]

theorem padded_lane (B : Array U8 64#usize) (j : Nat) (hj : j < 25) :
    (paddedState B).val[j]! = if j < 17 then rateLane B.val j else 0#u64 := by
  unfold paddedState
  rw [Array.make_val, getElem!_pos _ j (by simp; omega), List.getElem_ofFn]

theorem rate_bit (msg : List U8) (j z : Nat) (hz : z < 64) :
    (rateLane msg j).bv.getLsbD z = (padByte msg (8 * j + z / 8)).bv.getLsbD (z % 8) := by
  unfold rateLane
  rw [from_le_bytes_bit _ z hz, Array.make_val]
  have hk : z / 8 < 8 := by omega
  generalize z / 8 = k at hk ⊢
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | omega | simp

theorem bit_u8 (x : U8) (j : Nat) : x.bv.getLsbD j = (b8 x).toNat.testBit j :=
  (testBit_b8 x j).symm

/-- The node path's padded block is the byte sponge's state after absorbing the 64 bytes and
padding with Keccak's domain byte `0x01` and the final `0x80` at byte 135. -/
theorem padded_toL (B : Array U8 64#usize) :
    toL (paddedState B) =
      xorByte (xorByte (xorG zeroL 0 64 (lg (B.val.map b8))) 64 0x01) 135 0x80 := by
  have hl : B.val.length = 64 := B.property
  apply lanes_ext
  intro t ht
  simp only [xorByte, xorG]
  rw [stBit_xorBits _ _ ht, stBit_xorBits _ _ ht, stBit_xorBits _ _ ht, stBit_zeroL t ht,
    stBit_toL _ ht, padded_lane _ _ (by omega)]
  by_cases h17 : t / 64 < 17
  · rw [if_pos h17, rate_bit _ _ _ (by omega),
      show 8 * (t / 64) + t % 64 / 8 = t / 8 by omega, show t % 64 % 8 = t % 8 by omega]
    unfold padByte
    rw [hl]
    by_cases h1 : t / 8 < 64
    · rw [if_pos h1, bit_u8]
      simp only [lg, List.getD_eq_getElem?_getD, List.getElem?_map, Nat.mul_zero, Nat.sub_zero,
        Nat.zero_add, getElem!_pos B.val (t / 8) (by omega)]
      simp only [List.getElem?_eq_getElem (show t / 8 < B.val.length by omega), Option.map_some,
        Option.getD_some, decide_eq_true (show 0 ≤ t ∧ t < 8 * 64 by omega), Bool.true_and,
        decide_eq_false (show ¬ (8 * 64 ≤ t ∧ t < 8 * 64 + 8) by omega),
        decide_eq_false (show ¬ (8 * 135 ≤ t ∧ t < 8 * 135 + 8) by omega), Bool.false_and,
        Bool.xor_false, Bool.false_xor]
    · rw [if_neg h1]
      by_cases h2 : t / 8 = 64
      · rw [if_pos h2, bit_u8]
        simp only [show ¬ (8 * 0 ≤ t ∧ t < 8 * (0 + 64)) by omega,
          show 8 * 64 ≤ t ∧ t < 8 * 64 + 8 by omega, show ¬ (8 * 135 ≤ t ∧ t < 8 * 135 + 8) by
            omega, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_xor,
          Bool.xor_false]
        rw [show t - 8 * 64 = t % 8 by omega]
        rfl
      · rw [if_neg h2]
        by_cases h3 : t / 8 = 135
        · rw [if_pos h3, bit_u8]
          simp only [show ¬ (8 * 0 ≤ t ∧ t < 8 * (0 + 64)) by omega,
            show ¬ (8 * 64 ≤ t ∧ t < 8 * 64 + 8) by omega,
            show 8 * 135 ≤ t ∧ t < 8 * 135 + 8 by omega, decide_true, decide_false,
            Bool.false_and, Bool.true_and, Bool.false_xor]
          rw [show t - 8 * 135 = t % 8 by omega]
          rfl
        · rw [if_neg h3, bit_u8]
          simp only [show ¬ (8 * 0 ≤ t ∧ t < 8 * (0 + 64)) by omega,
            show ¬ (8 * 64 ≤ t ∧ t < 8 * 64 + 8) by omega,
            show ¬ (8 * 135 ≤ t ∧ t < 8 * 135 + 8) by omega, decide_false, Bool.false_and,
            Bool.false_xor]
          show Nat.testBit 0 _ = false
          exact Nat.zero_testBit _
  · rw [if_neg h17]
    simp only [show ¬ (8 * 0 ≤ t ∧ t < 8 * (0 + 64)) by omega,
      show ¬ (8 * 64 ≤ t ∧ t < 8 * 64 + 8) by omega,
      show ¬ (8 * 135 ≤ t ∧ t < 8 * 135 + 8) by omega, decide_false, Bool.false_and,
      Bool.false_xor]
    exact BitVec.getLsbD_zero

/-- The node path's digest, byte `k`. -/
theorem digest_byte (T : Array U64 25#usize) (k : Nat) (hk : k < 32) :
    (digestOf T).val[k]! = byteU T k := by
  have L : ∀ x : U64, (core.num.U64.to_le_bytes x).val.length = 8 :=
    fun x => (core.num.U64.to_le_bytes x).property
  unfold digestOf
  rw [Array.make_val]
  rcases (show k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) by omega) with
    h | h | h | h
  · have e := le_bytes_byteU T 0 k (by decide) h
    rw [Nat.zero_add, show (0 : Nat) / 8 = 0 from rfl] at e
    simp (disch := (simp only [L, List.length_append]; omega)) only [List.getElem!_append_left]
    exact e
  · have e := le_bytes_byteU T 8 (k - 8) (by decide) (by omega)
    rw [show 8 + (k - 8) = k by omega, show (8 : Nat) / 8 = 1 from rfl] at e
    simp (disch := (simp only [L, List.length_append]; omega)) only [List.getElem!_append_left,
      List.getElem!_append_right, L, List.length_append, Nat.reduceAdd]
    exact e
  · have e := le_bytes_byteU T 16 (k - 16) (by decide) (by omega)
    rw [show 16 + (k - 16) = k by omega, show (16 : Nat) / 8 = 2 from rfl] at e
    simp (disch := (simp only [L, List.length_append]; omega)) only [List.getElem!_append_left,
      List.getElem!_append_right, L, List.length_append, Nat.reduceAdd]
    exact e
  · have e := le_bytes_byteU T 24 (k - 24) (by decide) (by omega)
    rw [show 24 + (k - 24) = k by omega, show (24 : Nat) / 8 = 3 from rfl] at e
    simp (disch := (simp only [L, List.length_append]; omega)) only [List.getElem!_append_left,
      List.getElem!_append_right, L, List.length_append, Nat.reduceAdd]
    exact e

/-- The node path's permuted block is the byte sponge's padded state. -/
theorem padded_hash (B : Array U8 64#usize) :
    keccakPL 24 (toL (paddedState B)) =
      Keccak.SpongeBytes.pad 136 0x01 (absorb 136 (zeroL, 0) (B.val.map b8)) := by
  have hl : (B.val.map b8).length = 64 := by rw [List.length_map]; exact B.property
  rw [absorb_lt 136 _ zeroL 0 (by omega), hl]
  unfold Keccak.SpongeBytes.pad
  rw [padded_toL]

/-- The node path, with the SHA-3 instructions' permutation or without, is the portable
Keccak-f[1600] on the padded block, read out as the digest. -/
theorem node64_eq (B : Array U8 64#usize) :
    node.keccak256_64 B = ok (digestOf (ofL (keccakPL 24 (toL (paddedState B))))) := by
  unfold node.keccak256_64 node.lanes_0_to_3 simd.neon.keccak_f1600_lanes_0_to_3_sha3
  cases hc : cpuHasSha3
  · simp only [padded_block_eq, bind_ok, simd.neon.sha3_available, hc, Bool.false_eq_true, ite_false,
      bind_wipe_frames_pair, wipe.wipe, wipe.wipe_digest, bind_ok_eq, Std.bind_assoc]
    have h := keccak_kmac.lanes_0_to_3_eq (paddedState B) node.digest_bytes
    simp only [bind_tc_eq] at h
    calc _ = (do let r ← scalar.keccak_f1600_lanes_0_to_3 (paddedState B); node.digest_bytes r.1) := by
          congr 1
      _ = _ := by rw [h, portable_spec, bind_ok, digest_bytes_eq]
  · simp only [padded_block_eq, bind_ok, simd.neon.sha3_available, hc, ite_true,
      massert_ok _ trivial, bind_wipe_frames, wipe.wipe, wipe.wipe_digest, bind_ok_eq,
      Std.uncurry_apply_pair, Std.bind_assoc]
    have h := Neon.neon_lanes_0_to_3_eq (paddedState B) node.digest_bytes
    simp only [bind_tc_eq] at h
    rw [h, portable_spec, bind_ok, digest_bytes_eq]

/-- `fips202::keccak256` on a 64-byte input is Keccak-256. -/
theorem keccak256_spec_64 (data : Slice U8) (h64 : data.val.length = 64) :
    fips202.keccak256 data = ok (arrOf (Keccak.Spec.Bytes.keccak256 (bytesOf data)).data.toList
      32#usize (by rw [keccak256_hash, hash_len 136 (by decide)]; rfl)) := by
  unfold fips202.keccak256 core.array.TryFromSharedArraySlice.try_from
  simp only [keccak_kmac.wipe.wipe_frames, keccak_kmac.wipe.wipe_node_frames, bind_ok,
    Std.bind_pure]
  rw [dif_pos (by rw [ueq, Slice.len_val]; exact h64), bind_ok]
  dsimp only
  rw [node64_eq]
  apply congrArg ok
  apply Aeneas.Std.Array.ext
  rw [← map_ofb8_b8 (digestOf _).val]
  simp only [arrOf, Array.make_val]
  congr 1
  rw [keccak256_hash, bytesOf_list, stream_eq 136 (by decide)]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_ofFn, Array.length_eq]; rfl
  · intro k h1 h2
    simp only [List.length_map, Array.length_eq] at h1
    have hk : k < 32 := h1
    rw [List.getElem_map, ← getElem!_pos _ k (by simp only [Array.length_eq]; exact h1),
      digest_byte _ k hk, byteU_spec _ k (by omega), toL_ofL, List.getElem_ofFn]
    unfold sqByte
    rw [Nat.zero_add, Nat.div_eq_of_lt (show k < 136 by omega),
      Nat.mod_eq_of_lt (show k < 136 by omega)]
    simp only [iterP]
    have hB : (Array.from data.val (by simp [h64]) : Array U8 64#usize).val = data.val := by
      simp only [Array.from_val]
    rw [padded_hash, hB]

/-- `fips202::keccak256` is Keccak-256 on every input. -/
theorem keccak256_all (data : Slice U8) :
    fips202.keccak256 data = ok (arrOf (Keccak.Spec.Bytes.keccak256 (bytesOf data)).data.toList
      32#usize (by rw [keccak256_hash, hash_len 136 (by decide)]; rfl)) := by
  by_cases h : data.val.length = 64
  · exact keccak256_spec_64 data h
  · exact keccak256_spec data h

end keccak_kmac.Sponge
