import AesGcm.Proofs.CtrSpec
import AesGcm.Proofs.GcmSeal

/-!
# SP 800-38A's CTR encryption octet by octet

Octet `i` of `Ctr.encrypt ciph T1 P` is `P_i ⊕` keystream octet `i` (`encrypt_data`), so a buffer
that is `P` XOR the keystream from octet 0 is the CTR encryption of `P` (`encrypt_of_xorAt`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.CtrMode

open Aead.Spec Aead.Spec.Gcm AesGcm.GhashHash AesGcm.GcmGctr AesGcm.GcmSeal

/-- One step of section 6.5's loop, as `Ctr.encrypt` folds it. -/
def estep (ciph : Block → Block) (T1 : Block) (P : ByteArray) (C : ByteArray) (j : Nat) :
    ByteArray :=
  C ++ xorBytes (slice P (16 * j) (16 * j + 16)) (toBytes (ciph (Ctr.counter T1 j)))

theorem encrypt_fold (ciph : Block → Block) (T1 : Block) (P : ByteArray) (m : Nat)
    (hm : 16 * m ≤ P.size + 15) :
    ((List.range m).foldl (estep ciph T1 P) ByteArray.empty).data.toList =
      (List.range (min (16 * m) P.size)).map (fun j => P.get! j ^^^ Ctr.keystream ciph T1 j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [estep, ByteArray.data_append, Array.toList_append, ih (by omega), xorBytes_data,
      slice_size]
    rw [show min (16 * (m + 1)) P.size = min (16 * m) P.size + min 16 (P.size - 16 * m) by omega,
      List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp only [Function.comp, Ctr.keystream]
    rw [slice_get! _ _ _ (by rw [slice_size]; exact hi), show min (16 * m) P.size = 16 * m by omega]
    have h1 : (16 * m + i) / 16 = m := by omega
    congr 1
    have hv : ∀ v : Block, v[(16 * m + i) % 16]'(by omega) = v[i]'(by omega) :=
      fun v => by congr 1; omega
    rw [hv, h1]
    simp [toBytes, ByteArray.get!, getElem!_pos, show i < 16 by omega]

/-- Section 6.5's CTR encryption, octet by octet. -/
theorem encrypt_data (ciph : Block → Block) (T1 : Block) (P : ByteArray) :
    (Ctr.encrypt ciph T1 P).data.toList =
      (List.range P.size).map (fun j => P.get! j ^^^ Ctr.keystream ciph T1 j) := by
  have := encrypt_fold ciph T1 P ((P.size + 15) / 16) (by omega)
  rw [show min (16 * ((P.size + 15) / 16)) P.size = P.size by omega] at this
  rw [← this]
  rfl

/-- A buffer that is `P` XOR the keystream from octet 0 is SP 800-38A's CTR encryption of `P`
(and, since CTR decryption is the same function, its decryption). -/
theorem encrypt_of_xorAt (ciph : Block → Block) (T1 : Block) (P C : List Std.U8)
    (hx : XorAt (Ctr.keystream ciph T1) 0 P C) :
    bytesOf C = Ctr.encrypt ciph T1 (bytesOf P) := by
  obtain ⟨hl, hx⟩ := hx
  apply ByteArray.ext
  apply Array.ext'
  rw [encrypt_data]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, bytesOf_size]
    simp [bytesOf, u8s, hl]
  · intro j h1 h2
    simp only [bytesOf, u8s, List.length_map] at h1
    replace h1 : j < P.length := by simpa [hl] using h1
    simp only [List.getElem_map, List.getElem_range]
    have hj := hx j (by omega)
    rw [Nat.zero_add] at hj
    rw [bytesOf_get! _ _ h1, ← hj]
    have hb : j < C.length := by omega
    simp [bytesOf, u8s, List.getElem?_eq_getElem hb]

end AesGcm.CtrMode
