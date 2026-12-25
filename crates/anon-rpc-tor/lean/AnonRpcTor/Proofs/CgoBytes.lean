import AnonRpcTor.Spec.Cgo
import AesGcm.Proofs.CtrEncrypt

/-!
# Proposal 359's octet strings as the code holds them

The code hashes a tweak as two lead blocks and the rest of the payload, and runs `PRF` as a
counter-mode keystream XORed into a buffer. These lemmas restate the specification's `UH` and
`CTR_n` in those shapes.
-/

namespace AnonRpcTor.Cgo

open Aead.Spec AnonRpcTor.Spec.Cgo AesGcm.GhashHash

theorem toBytes_size {n : Nat} (a : Vector UInt8 n) : (toBytes a).size = n := by
  simp [toBytes, ByteArray.size]

theorem get!_append (A B : ByteArray) (i : Nat) :
    (A ++ B).get! i = if i < A.size then A.get! i else B.get! (i - A.size) := by
  have hA : A.size = A.data.size := rfl
  by_cases h : i < A.size
  · simp only [ByteArray.get!, ByteArray.data_append, getElem!_def, Array.getElem?_append, ← hA, h,
      ↓reduceIte]
  · simp only [ByteArray.get!, ByteArray.data_append, getElem!_def, Array.getElem?_append, ← hA, h,
      ↓reduceIte]

theorem toBytes_get! (a : Vector UInt8 16) (j : Nat) (hj : j < 16) :
    (toBytes a).get! j = a[j] := by
  simp [toBytes, ByteArray.get!, getElem!_pos, hj]

/-- Padding a block followed by `X` gives that block, then the padded blocks of `X`. -/
theorem padBlocks_cons (a : Vector UInt8 16) (X : ByteArray) :
    Polyval.padBlocks (toBytes a ++ X) = a :: Polyval.padBlocks X := by
  unfold Polyval.padBlocks
  have hs : (toBytes a ++ X).size = 16 + X.size := by simp [toBytes_size]
  rw [hs, show (16 + X.size + 15) / 16 = (X.size + 15) / 16 + 1 by omega, List.range_succ_eq_map,
    List.map_cons, List.map_map]
  congr 1
  · apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn, get!_append, toBytes_size]
    simp [hj, toBytes_get! a j hj, show j < 16 + X.size by omega]
  · apply List.map_congr_left
    intro i _
    apply Vector.ext
    intro j hj
    simp only [Function.comp, Vector.getElem_ofFn, get!_append, toBytes_size]
    rw [show 16 * (i + 1) + j = 16 + (16 * i + j) by omega]
    simp only [show ¬ 16 + (16 * i + j) < 16 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases h : 16 * i + j < X.size
    · simp [h, show 16 + (16 * i + j) < 16 + X.size by omega]
    · simp [h, show ¬ 16 + (16 * i + j) < 16 + X.size by omega]

theorem padBlocks_empty : Polyval.padBlocks ByteArray.empty = [] := by
  simp [Polyval.padBlocks, ByteArray.size]

/-- `UH(K, T)` on one block. -/
theorem uh_block (K T : Vector UInt8 16) : uh K (toBytes T) = Polyval.polyval K [T] := by
  unfold uh
  rw [show toBytes T = toBytes T ++ ByteArray.empty by simp, padBlocks_cons, padBlocks_empty]

/-- `UH(K, a | b | X)` with two whole lead blocks. -/
theorem uh_lead (K a b : Vector UInt8 16) (X : ByteArray) :
    uh K (toBytes a ++ toBytes b ++ X) = Polyval.polyval K ([a, b] ++ Polyval.padBlocks X) := by
  unfold uh
  rw [ByteArray.append_assoc, padBlocks_cons, padBlocks_cons]
  rfl

theorem zeros_get! (n j : Nat) : (zeros n).get! j = 0 := by
  by_cases h : j < n
  · simp [zeros, ByteArray.get!, h]
  · simp [zeros, ByteArray.get!, h]
    rfl

theorem zeros_size (n : Nat) : (zeros n).size = n := by simp [zeros, ByteArray.size]

/-- Octet `j < n` of `CTR_n(K, X)` is keystream octet `j`. -/
theorem ctr_get! (ciph : Vector UInt8 16 → Vector UInt8 16) (T1 : Vector UInt8 16) (n j : Nat)
    (hj : j < n) : (Ctr.encrypt ciph T1 (zeros n)).get! j = Ctr.keystream ciph T1 j := by
  have h := AesGcm.CtrMode.encrypt_data ciph T1 (zeros n)
  have hl : j < (Ctr.encrypt ciph T1 (zeros n)).data.toList.length := by
    rw [h]; simp [zeros_size, hj]
  have e : (Ctr.encrypt ciph T1 (zeros n)).get! j =
      (Ctr.encrypt ciph T1 (zeros n)).data.toList[j] := by
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos _ _ (by simpa using hl)
  rw [e]
  simp only [h, List.getElem_map, List.getElem_range, zeros_get!, UInt8.zero_xor]

/-- Counter mode is the XOR with its keystream, the encryption of zeros. -/
theorem ctr_xor (ciph : Vector UInt8 16 → Vector UInt8 16) (T1 : Vector UInt8 16) (P : ByteArray) :
    Ctr.encrypt ciph T1 P = xorBytes P (Ctr.encrypt ciph T1 (zeros P.size)) := by
  apply ByteArray.ext
  apply Array.ext'
  rw [AesGcm.CtrMode.encrypt_data, AesGcm.GcmGctr.xorBytes_data]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  rw [ctr_get! ciph T1 P.size j hj]

end AnonRpcTor.Cgo
