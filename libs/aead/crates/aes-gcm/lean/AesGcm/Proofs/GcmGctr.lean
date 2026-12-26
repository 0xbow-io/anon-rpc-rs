import AesGcm.Proofs.GcmCtr

/-!
# GCTR octet by octet

Octet `j` of SP 800-38D section 6.5's `GCTR_K(ICB, X)` is `X_j ⊕ CIPH_K(inc_32^(j/16)(ICB))[j mod
16]` (`gctr_data`), the form the counter-mode loop's proof produces.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GcmGctr

open Aead.Spec Aead.Spec.Gcm

/-- Octet `j` of GCTR's keystream from `ICB`. -/
def ks (ciph : Block → Block) (ICB : Block) (j : Nat) : UInt8 :=
  (ciph (inc32^[j / 16] ICB))[j % 16]'(by omega)

/-- GCTR's output, octet by octet. -/
def gctrList (ciph : Block → Block) (ICB : Block) (X : ByteArray) : List UInt8 :=
  (List.range X.size).map fun j => X.get! j ^^^ ks ciph ICB j

theorem xorBytes_data (a k : ByteArray) :
    (xorBytes a k).data.toList = (List.range a.size).map fun i => a.get! i ^^^ k.get! i := by
  apply List.ext_getElem
  · simp [xorBytes]
  · intro i h1 h2
    simp [xorBytes, ByteArray.get, ByteArray.get!]
    simp only [List.length_map, List.length_range] at h2
    rw [getElem!_pos a.data i h2]

theorem slice_size (X : ByteArray) (a : Nat) : (slice X a (a + 16)).size = min 16 (X.size - a) := by
  simp [slice]; omega

theorem slice_get! (X : ByteArray) (a i : Nat) (hi : i < (slice X a (a + 16)).size) :
    (slice X a (a + 16)).get! i = X.get! (a + i) := by
  rw [slice_size] at hi
  simp [slice, ByteArray.get!, ByteArray.data_extract]
  have hs : a + i < X.data.size := by
    have : X.size = X.data.size := rfl
    omega
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos X.data (a + i) hs, Array.getElem_extract]

/-- One step of Algorithm 3's loop, as `gctr` folds it. -/
def gstep (ciph : Block → Block) (X : ByteArray) (acc : ByteArray × Block) (i : Nat) :
    ByteArray × Block :=
  (acc.1 ++ xorBytes (slice X (16 * i) (16 * i + 16)) (toBytes (ciph acc.2)), inc32 acc.2)

theorem fold_inv (ciph : Block → Block) (ICB : Block) (X : ByteArray) (m : Nat)
    (hm : 16 * m ≤ X.size + 15) :
    ((List.range m).foldl (gstep ciph X) (ByteArray.empty, ICB)).1.data.toList =
      (List.range (min (16 * m) X.size)).map (fun j => X.get! j ^^^ ks ciph ICB j) ∧
    ((List.range m).foldl (gstep ciph X) (ByteArray.empty, ICB)).2 = inc32^[m] ICB := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · simp only [gstep, ByteArray.data_append, Array.toList_append, ih1, ih2, xorBytes_data,
        slice_size]
      rw [show min (16 * (m + 1)) X.size = min (16 * m) X.size + min 16 (X.size - 16 * m) by omega,
        List.range_add, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp only [Function.comp, ks]
      rw [slice_get! _ _ _ (by rw [slice_size]; exact hi), show min (16 * m) X.size = 16 * m by omega]
      have h1 : (16 * m + i) / 16 = m := by omega
      have h2 : (16 * m + i) % 16 = i := by omega
      congr 1
      have hv : ∀ v : Block, v[(16 * m + i) % 16]'(by omega) = v[i]'(by omega) :=
        fun v => by congr 1
      rw [hv, h1]
      simp [toBytes, ByteArray.get!, getElem!_pos, show i < 16 by omega]
    · simp only [gstep, ih2]
      rw [Function.iterate_succ_apply']

/-- SP 800-38D section 6.5, Algorithm 3, octet by octet. -/
theorem gctr_data (ciph : Block → Block) (ICB : Block) (X : ByteArray) :
    (gctr ciph ICB X).data.toList = gctrList ciph ICB X := by
  unfold gctr gctrList
  split
  · rename_i h
    rw [h]
    rfl
  · have := (fold_inv ciph ICB X ((X.size + 15) / 16) (by omega)).1
    rw [show min (16 * ((X.size + 15) / 16)) X.size = X.size by omega] at this
    rw [← this]
    rfl

end AesGcm.GcmGctr
