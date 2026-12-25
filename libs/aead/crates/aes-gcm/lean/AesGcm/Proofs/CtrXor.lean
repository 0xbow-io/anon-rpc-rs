import AesGcm.Proofs.GcmXor
import AesGcm.Proofs.CtrSpec

/-!
# `ctr::xor`: the data XOR the leading octets of the keystream

`xor` (`src/ctr.rs`) XORs each whole eight octets of the data through two `u64` values
(`xor_words`) and the rest octet by octet (`xor_octets`), against a keystream at least as long.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.CtrXor

open AesGcm.GcmXor

theorem le_xor_byte64 (a b : Array Std.U8 8#usize) (k : Nat) (hk : k < 8) :
    ((core.num.U64.to_le_bytes (core.num.U64.from_le_bytes a ^^^ core.num.U64.from_le_bytes b)).val[k]!).bv =
      (a.val[k]!).bv ^^^ (b.val[k]!).bv := by
  have hla : a.val.length = 8 := by simp
  have hlb : b.val.length = 8 := by simp
  simp only [core.num.U64.to_le_bytes, core.num.U64.from_le_bytes, Std.Array.from_val]
  rw [List.getElem!_map_eq _ _ _ (by simp; omega)]
  apply (Byte.eq_iff _ _).mpr
  intro i hi
  simp only [Byte.testBit]
  rw [← Byte.testBit, BitVec.toLEBytes_getElem!_testBit _ _ _ hi]
  rw [show ∀ x y : Std.U64, U64.bv (x ^^^ y) = x.bv ^^^ y.bv from fun _ _ => rfl,
    BitVec.getElem!_eq_testBit_toNat, BitVec.toNat_xor, Nat.testBit_xor,
    BitVec.toNat_cast, BitVec.toNat_cast, ← BitVec.getElem!_eq_testBit_toNat,
    ← BitVec.getElem!_eq_testBit_toNat, BitVec.fromLEBytes_getElem!, BitVec.fromLEBytes_getElem!,
    show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega,
    List.getElem!_map_eq _ _ _ (show k < a.val.length by omega),
    List.getElem!_map_eq _ _ _ (show k < b.val.length by omega), BitVec.toNat_xor, Nat.testBit_xor]

/-- `o'` is `o` XOR the leading octets of `k`. -/
def OctXor (o o' k : List Std.U8) : Prop :=
  o'.length = o.length ∧ ∀ j < o.length, (o'[j]!).bv = (o[j]!).bv ^^^ (k[j]!).bv

theorem xor_octets_spec (octets keys : Slice Std.U8) (h : octets.length ≤ keys.length) :
    ctr.xor_octets octets keys ⦃ r => OctXor octets.val r.val keys.val ⦄ := by
  unfold ctr.xor_octets ctr.xor_octets_loop
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Std.Usize) => octets.length - x.2.val)
    (fun x => x.1.length = octets.length ∧ x.2.val ≤ octets.length ∧
      (∀ j < x.2.val, (x.1.val[j]!).bv = (octets.val[j]!).bv ^^^ (keys.val[j]!).bv) ∧
      ∀ j, x.2.val ≤ j → x.1.val[j]! = octets.val[j]!)
  · rintro ⟨t, j⟩ ⟨htl, hj, hlo, hhi⟩
    simp only at htl hj hlo hhi ⊢
    unfold ctr.xor_octets_loop.body
    dsimp only
    split
    · rename_i hlt
      split
      · rename_i hlt2
        step*
        refine ⟨by simp_all, by scalar_tac, ?_, ?_, by scalar_tac⟩
        · intro m hm
          rw [s_post, i5_post] at *
          by_cases e : m = j.val
          · subst e
            simp only [Slice.set_val_eq]
            have e4 : i4 = t.val[j.val]! := by rw [i4_post, getElem!_pos]
            have e3 : i3 = keys.val[j.val]! := by rw [i3_post, getElem!_pos]
            rw [lset_self _ _ _ (by scalar_tac)]
            simp only [i5_post1, e3, e4, hhi j.val le_rfl]
          · simp only [Slice.set_val_eq]
            rw [lset_ne _ _ _ _ e]
            exact hlo m (by omega)
        · intro m hm
          rw [s_post, i5_post] at *
          simp only [Slice.set_val_eq]
          rw [lset_ne _ _ _ _ (by omega)]
          exact hhi m (by omega)
      · rename_i hge
        exfalso
        have : j.val < octets.length := by scalar_tac
        have : keys.length ≤ j.val := by scalar_tac
        omega
    · simp only [WP.spec_ok]
      have : j.val = octets.val.length := by scalar_tac
      exact ⟨htl, fun m hm => hlo m (by omega)⟩
  · exact ⟨rfl, by simp, by simp, by simp⟩

/-- Each word of `w'` is that of `w` XOR that of `k`, octet by octet. -/
def WordXor (w w' k : List (Array Std.U8 8#usize)) : Prop :=
  w'.length = w.length ∧ ∀ i < w.length, ∀ b < 8,
    ((w'[i]!).val[b]!).bv = ((w[i]!).val[b]!).bv ^^^ ((k[i]!).val[b]!).bv

@[step] theorem from_ne_step (a : Array Std.U8 8#usize) :
    core.num.U64.from_ne_bytes a ⦃ r => r = core.num.U64.from_le_bytes a ⦄ := by
  simp [core.num.U64.from_ne_bytes]

@[step] theorem to_ne_step (x : Std.U64) :
    core.num.U64.to_ne_bytes x ⦃ r => r = core.num.U64.to_le_bytes x ⦄ := by
  simp [core.num.U64.to_ne_bytes]

theorem xor_words_spec (words keys : Slice (Array Std.U8 8#usize))
    (h : words.length ≤ keys.length) :
    ctr.xor_words words keys ⦃ r => WordXor words.val r.val keys.val ⦄ := by
  unfold ctr.xor_words ctr.xor_words_loop
  apply loop.spec_decr_nat
    (fun (x : Slice (Array Std.U8 8#usize) × Std.Usize) => words.length - x.2.val)
    (fun x => x.1.length = words.length ∧ x.2.val ≤ words.length ∧
      (∀ i < x.2.val, ∀ b < 8,
        ((x.1.val[i]!).val[b]!).bv = ((words.val[i]!).val[b]!).bv ^^^ ((keys.val[i]!).val[b]!).bv) ∧
      ∀ i, x.2.val ≤ i → x.1.val[i]! = words.val[i]!)
  · rintro ⟨t, j⟩ ⟨htl, hj, hlo, hhi⟩
    simp only at htl hj hlo hhi ⊢
    unfold ctr.xor_words_loop.body
    dsimp only
    split
    · rename_i hlt
      split
      · rename_i hlt2
        step as ⟨a, ha⟩
        step as ⟨i3, hi3⟩
        step as ⟨a1, ha1⟩
        step as ⟨i4, hi4⟩
        simp only [lift, bind_ok]
        step as ⟨a2, ha2⟩
        step as ⟨t1, ht1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by simp_all, by scalar_tac, ?_, ?_, by scalar_tac⟩
        · intro m hm b hb
          rw [ht1] at *
          by_cases e : m = j.val
          · subst e
            simp only [Slice.set_val_eq]
            have ea : a = t.val[j.val]! := by rw [ha, getElem!_pos]
            have ea1 : a1 = keys.val[j.val]! := by rw [ha1, getElem!_pos]
            rw [lset_self _ _ _ (by scalar_tac), ha2, hi3, hi4]
            rw [le_xor_byte64 _ _ _ hb, ea, ea1, hhi j.val le_rfl]
          · simp only [Slice.set_val_eq]
            rw [lset_ne _ _ _ _ e]
            exact hlo m (by omega) b hb
        · intro m hm
          rw [ht1] at *
          simp only [Slice.set_val_eq]
          rw [lset_ne _ _ _ _ (by omega)]
          exact hhi m (by omega)
      · rename_i hge
        exfalso
        have : j.val < words.length := by scalar_tac
        have : keys.length ≤ j.val := by scalar_tac
        omega
    · simp only [WP.spec_ok]
      have : j.val = words.val.length := by scalar_tac
      exact ⟨htl, fun m hm => hlo m (by omega)⟩
  · exact ⟨rfl, by simp, by simp, by simp⟩

/-! ## Chunks -/

theorem getElem!_app_lt {α : Type} [Inhabited α] (a b : List α) (j : Nat) (h : j < a.length) :
    (a ++ b)[j]! = a[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_left h]

theorem getElem!_app_ge {α : Type} [Inhabited α] (a b : List α) (j : Nat) (h : a.length ≤ j) :
    (a ++ b)[j]! = b[j - a.length]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_right h]

theorem flat_length {T : Type} {N : Std.Usize} (l : List (Array T N)) :
    (l.flatMap (fun a => a.val)).length = l.length * N.val := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, ih, a.property, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

theorem flat_getElem! {T : Type} [Inhabited T] {N : Std.Usize} (l : List (Array T N)) (i b : Nat)
    (hi : i < l.length) (hb : b < N.val) :
    (l.flatMap (fun a => a.val))[i * N.val + b]! = (l[i]!).val[b]! := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, getElem!_app_lt _ _ _ (by rw [a.property]; exact hb)]
      simp
    | succ i =>
      rw [getElem!_app_ge _ _ _ (by rw [a.property, Nat.succ_mul]; omega), a.property,
        show (i + 1) * N.val + b - N.val = i * N.val + b by rw [Nat.succ_mul]; omega,
        ih i (by simp at hi; omega)]
      simp

theorem chunksOf_val_length {T : Type} (N : Std.Usize) (s : Slice T) :
    (chunksOf N s).val.length = s.length / N.val := by
  simp [chunksOf, Slice.length]

theorem chunksOf_getElem! {T : Type} [Inhabited T] (N : Std.Usize) (s : Slice T) (i b : Nat)
    (hi : i < s.length / N.val) (hb : b < N.val) :
    ((chunksOf N s).val[i]!).val[b]! = s.val[i * N.val + b]! := by
  have hl := chunksOf_val_length N s
  rw [getElem!_pos _ i (by rw [hl]; exact hi)]
  simp only [chunksOf, Slice.from_val, List.getElem_ofFn, chunkAt, Std.Array.from_val]
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left_iff.mpr (fun h => absurd hb h), List.getElem?_drop]

theorem flat_chunks {T : Type} [Inhabited T] (N : Std.Usize) (s : Slice T) (j : Nat)
    (hj : j < s.length / N.val * N.val) (hN : 0 < N.val) :
    ((chunksOf N s).val.flatMap (fun a => a.val))[j]! = s.val[j]! := by
  have hq : j / N.val < s.length / N.val := by
    rw [Nat.div_lt_iff_lt_mul hN]; exact hj
  have e : j = j / N.val * N.val + j % N.val := (Nat.div_add_mod' j N.val).symm
  rw [e, flat_getElem! _ _ _ (by rw [chunksOf_val_length]; exact hq) (Nat.mod_lt _ hN),
    chunksOf_getElem! _ _ _ _ hq (Nat.mod_lt _ hN)]

/-! ## `xor` -/

/-- `d` is `d0` XOR the leading octets of `k`, octet by octet. -/
def XorOf (d0 d k : List Std.U8) : Prop :=
  d.length = d0.length ∧ ∀ j < d0.length, (d[j]!).bv = (d0[j]!).bv ^^^ (k[j]!).bv

/-- `xor(data, keystream)` XORs the data with the leading octets of a keystream at least as
long. -/
@[step] theorem xor_spec (data keystream : Slice Std.U8) (h : data.length ≤ keystream.length) :
    ctr.xor data keystream ⦃ r => XorOf data.val r.val keystream.val ⦄ := by
  unfold ctr.xor
  have hm : (Slice.len data ≤ Slice.len keystream) = True := by
    simp only [eq_iff_iff, iff_true]; scalar_tac
  simp only [massert, hm, ↓reduceIte, bind_ok, core.slice.Slice.as_chunks_mut,
    core.slice.Slice.as_chunks, show ¬ (8#usize).val = 0 by decide]
  have hw := chunksOf_val_length 8#usize data
  have hk := chunksOf_val_length 8#usize keystream
  have h8 : (8#usize).val = 8 := rfl
  rw [h8] at hw hk
  step with xor_words_spec (chunksOf 8#usize data) (chunksOf 8#usize keystream)
    (by simp only [Slice.length, hw, hk]; exact Nat.div_le_div_right h) as ⟨w1, hw1x⟩
  obtain ⟨hw1l, hw1⟩ := hw1x
  have hw1v : w1.val.length = data.length / 8 := by rw [hw1l, hw]
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = 8 * (data.length / 8) := by
    rw [hi3]; simp only [Slice.len_val, Slice.length] at hw1v ⊢; rw [hw1v]
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  have hle : i3.val ≤ keystream.length := by
    rw [hi3v]; have := Nat.mul_div_le data.length 8; omega
  simp only [show i3 ≤ keystream.length from hle, ↓reduceIte, bind_ok,
    core.option.Option.unwrap_or_default]
  have hrest : (chunksRest 8#usize data).val.length = data.length - data.length / 8 * 8 := by
    simp [chunksRest, Slice.length]
  step with xor_octets_spec (chunksRest 8#usize data) (keystream.drop i3)
    (by simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop] at hrest hi3v h ⊢
        rw [hrest, hi3v]; omega) as ⟨r1, hr1x⟩
  obtain ⟨hr1l, hr1⟩ := hr1x
  simp only [unchunk]
  have hflat := flat_length w1.val
  have hlen : (w1.val.flatMap (fun a => a.val) ++ r1.val).length = data.val.length := by
    rw [List.length_append, hflat, hw1v, hr1l, hrest, h8]
    simp only [Slice.length]
    have := Nat.div_mul_le_self data.val.length 8
    omega
  have hmax : (w1.val.flatMap (fun a => a.val) ++ r1.val).length ≤ Usize.max := by
    rw [hlen]; exact data.property
  simp only [hmax, ↓reduceDIte]
  refine ⟨by simp [hlen], fun j hj => ?_⟩
  simp only [Slice.from_val]
  have hdl : data.val.length = data.length := rfl
  by_cases hjw : j < data.length / 8 * 8
  · rw [getElem!_app_lt _ _ _ (by rw [hflat, hw1v, h8]; exact hjw)]
    have hq : j / 8 < data.length / 8 := by omega
    have e : j = j / 8 * 8 + j % 8 := (Nat.div_add_mod' j 8).symm
    have hb := hw1 (j / 8) (by rw [hw]; exact hq) (j % 8) (Nat.mod_lt _ (by decide))
    have hf := flat_getElem! (N := 8#usize) w1.val (j / 8) (j % 8) (by rw [hw1v]; exact hq)
      (Nat.mod_lt _ (by decide))
    have hcd := chunksOf_getElem! (8#usize) data (j / 8) (j % 8) (by rw [h8]; exact hq)
      (Nat.mod_lt _ (by decide))
    have hck := chunksOf_getElem! (8#usize) keystream (j / 8) (j % 8)
      (by rw [h8]; exact lt_of_lt_of_le hq (Nat.div_le_div_right h)) (Nat.mod_lt _ (by decide))
    rw [h8] at hf hcd hck
    rw [e, hf, hb, hcd, hck]
  · rw [getElem!_app_ge _ _ _ (by rw [hflat, hw1v, h8]; omega), hflat, hw1v, h8]
    have hj' : j - data.length / 8 * 8 < (chunksRest 8#usize data).val.length := by
      rw [hrest]; omega
    rw [hr1 _ hj']
    simp only [chunksRest, Slice.from_val, Slice.getElem!_val_drop, h8]
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop,
      List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop, hi3v]
    simp only [Slice.length] at hjw
    rw [show data.val.length / 8 * 8 + (j - data.val.length / 8 * 8) = j by omega,
      show 8 * (data.length / 8) + (j - data.val.length / 8 * 8) = j by
        simp only [Slice.length]; omega]

end AesGcm.CtrXor
