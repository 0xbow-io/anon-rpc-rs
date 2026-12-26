import AesGcm.Proofs.BitslicedPack

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Bitsliced

/-- The circuit's eight outputs, on any type with the three gates. -/
def sboxOut {α : Type} [Inhabited α] (xr nd : α → α → α) (nt : α → α) (env : List α) : List α :=
  outIdx.map fun i => (evalG xr nd nt env prog)[i]!

theorem sboxOut_length {α : Type} [Inhabited α] (xr nd : α → α → α) (nt : α → α) (env : List α) :
    (sboxOut xr nd nt env).length = (8#usize).val := by
  simp [sboxOut, outIdx]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sub_bytes_bits (a0 a1 a2 a3 a4 a5 a6 a7 : Std.U64) :
    aes.bitsliced.sub_bytes (Array.make 8#usize [a0, a1, a2, a3, a4, a5, a6, a7]) ⦃ r =>
      ∀ b < 8, word r b = (sboxOut (· ^^^ ·) (· &&& ·) (~~~ ·)
        [a0.bv, a1.bv, a2.bv, a3.bv, a4.bv, a5.bv, a6.bv, a7.bv])[b]! ⦄ := by
  unfold aes.bitsliced.sub_bytes aes.bitsliced.sbox_linear aes.bitsliced.sbox_inverse_in
    aes.bitsliced.sbox_inverse aes.bitsliced.sbox_products aes.bitsliced.sbox_output
  step*
  intro b hb
  simp only [Array.make_val, l8_0, l8_1, l8_2, l8_3, l8_4, l8_5, l8_6, l8_7,
    List.getElem_cons_succ, List.getElem_cons_zero, List.getElem!_cons_succ,
    List.getElem!_cons_zero] at *
  subst_vars
  interval_cases b <;> simp only [word_make, l8!_0, l8!_1, l8!_2, l8!_3, l8!_4, l8!_5, l8!_6,
    l8!_7] <;> simp only [*, UScalar.bv_not, List.getElem_cons_succ, List.getElem_cons_zero] <;> rfl

theorem sboxOut_map_bit (env : List (BitVec 64)) (p b : Nat) (hp : p < 64) (hb : b < 8) :
    ((sboxOut (· ^^^ ·) (· &&& ·) (~~~ ·) env)[b]!).getLsbD p =
      (sboxOut Bool.xor Bool.and Bool.not (env.map fun w => w.getLsbD p))[b]! := by
  have hd : (fun w : BitVec 64 => w.getLsbD p) default = default := by
    show (0 : BitVec 64).getLsbD p = false
    simp
  have hm := evalG_map (fun w : BitVec 64 => w.getLsbD p) hd
    (xr := (· ^^^ ·)) (nd := (· &&& ·)) (nt := (~~~ ·))
    (xr' := Bool.xor) (nd' := Bool.and) (nt' := Bool.not)
    (by intro a c; simp) (by intro a c; simp) (by intro a; simp [hp]) env prog
  have hl : b < outIdx.length := by simp [outIdx]; omega
  simp only [sboxOut]
  rw [getElem!_pos _ b (by simpa using hl), getElem!_pos _ b (by simpa using hl),
    List.getElem_map, List.getElem_map]
  have := map_getElem! (fun w : BitVec 64 => w.getLsbD p) hd
    (evalG (· ^^^ ·) (· &&& ·) (~~~ ·) env prog) outIdx[b]
  rw [hm] at this
  exact this.symm

/-- FIPS 197 section 5.1.1: `sub_bytes` applies `SUBBYTES()` to each of the four sliced
states. -/
@[step] theorem sub_bytes_spec (q : Array Std.U64 8#usize) (B : Nat → Aead.Spec.Aes.State)
    (hq : Holds q B) :
    aes.bitsliced.sub_bytes q ⦃ r => Holds r (fun k => Aead.Spec.Aes.subBytes (B k)) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := arr8 q
  step with sub_bytes_bits a0 a1 a2 a3 a4 a5 a6 a7 as ⟨r, hr⟩
  intro k hk i hi b hb
  have hp : pos k i < 64 := by simp only [pos]; omega
  rw [hr b hb, sboxOut_map_bit _ _ _ hp hb]
  set x := ((B k)[i]!).toNat with hx
  have hx256 : x < 256 := UInt8.toNat_lt _
  have hbit : ∀ j < 8, x.testBit j = ((B k)[i]!).toBitVec.getLsbD j := by
    intro j _
    rw [hx, ← UInt8.toNat_toBitVec, BitVec.testBit_toNat]
  have henv : ([a0.bv, a1.bv, a2.bv, a3.bv, a4.bv, a5.bv, a6.bv, a7.bv].map
      fun w => w.getLsbD (pos k i)) = (List.range 8).map x.testBit := by
    have h := fun j (hj : j < 8) => hq k hk i hi j hj
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
    have h6 := h 6 (by omega); have h7 := h 7 (by omega)
    simp only [word_make, l8!_0, l8!_1, l8!_2, l8!_3, l8!_4, l8!_5, l8!_6,
      l8!_7] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega),
      hbit 3 (by omega), hbit 4 (by omega), hbit 5 (by omega), hbit 6 (by omega),
      hbit 7 (by omega)]
  have hl : b < outIdx.length := by simp [outIdx]; omega
  rw [henv, sboxOut, getElem!_pos _ b (by simpa using hl), List.getElem_map,
    ← getElem!_pos outIdx b hl, sbox_circuit x hx256 b hb]
  show _ = ((Aead.Spec.Aes.subBytes (B k))[i]!).toBitVec.getLsbD b
  rw [getElem!_pos _ i hi]
  simp only [Aead.Spec.Aes.subBytes, Vector.getElem_map, Aead.Spec.Tables.sbox_eq_table]
  rw [getElem!_pos _ x (by simpa using hx256), ← getElem!_pos (B k) i hi, ← UInt8.toNat_toBitVec,
    BitVec.testBit_toNat]
  rfl

end AesGcm.Bitsliced
