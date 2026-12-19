import AesGcm.Proofs.BitslicedEncrypt
import AesGcm.Proofs.BitslicedUnpack
import AesGcm.Proofs.Wipe

/-!
# The key schedule against FIPS 197 section 5.2

`sub_word` (`src/aes/mod.rs`) is `SUBWORD()` through the bitsliced S-box, and `key_expansion` is
Algorithm 2, `KEYEXPANSION()`, for 16-, 24- and 32-octet keys.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.AesKey

open Aead.Spec AesGcm.Bitsliced

/-- An extracted word as the specification's word. -/
def wv (a : Array Std.U8 4#usize) : Aes.Word :=
  ⟨(a.val.map fun x => UInt8.ofBitVec x.bv).toArray, by simp⟩

theorem wv_getElem (a : Array Std.U8 4#usize) (j : Nat) (hj : j < 4) :
    (wv a)[j] = UInt8.ofBitVec (a.val[j]'(by simp; omega)).bv := by
  simp [wv]

theorem sv_getElem (a : Array Std.U8 16#usize) (j : Nat) (hj : j < 16) :
    (sv a)[j] = UInt8.ofBitVec (a.val[j]'(by simp; omega)).bv := by
  simp [sv]

/-- Section 5.2's `SUBWORD()`: `sub_word` applies `SBOX()` to each octet of the word. -/
@[step] theorem sub_word_spec (word : Array Std.U8 4#usize) :
    aes.sub_word word ⦃ r => wv r = Aes.subWord (wv word) ⦄ := by
  unfold aes.sub_word
  step*
  have h0 := out_post 0 (by omega)
  simp only [blocksOf] at h0
  subst_vars
  apply Vector.ext
  intro j hj
  have hs := congrArg (fun s : Aes.State => s[j]'(by omega)) h0
  simp only [Aes.subBytes, Vector.getElem_map, sv_getElem _ j (by omega)] at hs
  simp only [Aes.subWord, Vector.getElem_map, wv_getElem _ j hj]
  interval_cases j <;> simp_all [getElem!_pos, Array.repeat]

/-- The zero word, Algorithm 2's default for an index past the schedule. -/
abbrev zw : Aes.Word := #v[0, 0, 0, 0]

/-- One step of Algorithm 2's second loop, as `Aes.keyExpansion` folds it. -/
def kstep (Nk : Nat) (w : Array Aes.Word) (i : Nat) : Array Aes.Word :=
  let temp := w.getD (i - 1) #v[0, 0, 0, 0]
  let temp :=
    if i % Nk = 0 then Aes.xorWord (Aes.subWord (Aes.rotWord temp)) (Aes.rcon (i / Nk))
    else if Nk > 6 ∧ i % Nk = 4 then Aes.subWord temp
    else temp
  w.push (Aes.xorWord (w.getD (i - Nk) #v[0, 0, 0, 0]) temp)

/-- Algorithm 2's first `Nk` words. -/
def w0 (Nk : Nat) (key : ByteArray) : Array Aes.Word :=
  Array.ofFn (n := Nk) fun i => Vector.ofFn fun j => key.get! (4 * i.val + j.val)

/-- Algorithm 2's words `w[0..n-1]`. -/
def kpre (Nk : Nat) (key : ByteArray) (n : Nat) : Array Aes.Word :=
  (List.range' Nk (n - Nk)).foldl (kstep Nk) (w0 Nk key)

theorem keyExpansion_eq (Nk Nr : Nat) (key : ByteArray) :
    Aes.keyExpansion Nk Nr key = kpre Nk key (4 * Nr + 4) := rfl

theorem kpre_succ (Nk : Nat) (key : ByteArray) (n : Nat) (h : Nk ≤ n) :
    kpre Nk key (n + 1) = kstep Nk (kpre Nk key n) n := by
  simp only [kpre]
  rw [show n + 1 - Nk = n - Nk + 1 by omega, List.range'_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  congr 1
  omega

theorem kpre_nk (Nk : Nat) (key : ByteArray) : kpre Nk key Nk = w0 Nk key := by
  simp [kpre]

theorem kpre_size (Nk : Nat) (key : ByteArray) (n : Nat) (h : Nk ≤ n) :
    (kpre Nk key n).size = n := by
  induction n, h using Nat.le_induction with
  | base => simp [kpre_nk, w0]
  | succ n hn ih => rw [kpre_succ _ _ _ hn, kstep]; simp [ih]

theorem getD_push_lt (w : Array Aes.Word) (x d : Aes.Word) (m : Nat) (hm : m < w.size) :
    (w.push x).getD m d = w.getD m d := by
  simp [Array.getD, hm, Array.getElem_push, show m < w.size + 1 by omega]

theorem getD_push_eq (w : Array Aes.Word) (x d : Aes.Word) (m : Nat) (hm : m = w.size) :
    (w.push x).getD m d = x := by
  subst hm
  simp [Array.getD]

/-- The key's octets as Algorithm 2's `key`. -/
def keyBytes (key : Slice Std.U8) : ByteArray := ⟨(key.val.map fun x => UInt8.ofBitVec x.bv).toArray⟩

/-- Table 5's round constants: `RCON[j]` is the left octet of `Rcon[j + 1]`. -/
theorem rcon_getElem (j : Nat) (hj : j < 10) :
    UInt8.ofBitVec (aes.RCON.val[j]!).bv = Aes.rconByte (j + 1) := by
  unfold aes.RCON
  interval_cases j <;> decide +kernel

theorem set_getElem!_ne {α : Type} [Inhabited α] {n : Std.Usize} (w : Array α n) (i : Std.Usize)
    (x : α) (m : Nat) (h : m ≠ i.val) : (w.set i x).val[m]! = w.val[m]! := by
  simp only [Std.Array.set]
  simp [Ne.symm h]

theorem set_getElem!_eq {α : Type} [Inhabited α] {n : Std.Usize} (w : Array α n) (i : Std.Usize)
    (x : α) (h : i.val < n.val) : (w.set i x).val[i.val]! = x := by
  simp [Std.Array.set, h]

/-- Algorithm 2's `temp` for word `i`. -/
def tempSpec (Nk i : Nat) (t : Aes.Word) : Aes.Word :=
  if i % Nk = 0 then Aes.xorWord (Aes.subWord (Aes.rotWord t)) (Aes.rcon (i / Nk))
  else if Nk > 6 ∧ i % Nk = 4 then Aes.subWord t
  else t

theorem kstep_eq (Nk : Nat) (w : Array Aes.Word) (i : Nat) :
    kstep Nk w i = w.push (Aes.xorWord (w.getD (i - Nk) zw) (tempSpec Nk i (w.getD (i - 1) zw))) :=
  rfl

theorem loop1_body (key : ByteArray) (nk total : Std.Usize) (w : Array (Array Std.U8 4#usize) 60#usize)
    (i : Std.Usize) (htot : total.val ≤ 60)
    (hrc : total.val ≤ 11 * nk.val) (hi : nk.val ≤ i.val) (hit : i.val < total.val)
    (hw : ∀ m < i.val, wv (w.val[m]!) = (kpre nk.val key i.val).getD m zw) :
    aes.key_expansion_loop1.body nk total w i ⦃ r => ∃ w' i', r = ControlFlow.cont (w', i') ∧
      i'.val = i.val + 1 ∧ ∀ m < i'.val, wv (w'.val[m]!) = (kpre nk.val key i'.val).getD m zw ⦄ := by
  unfold aes.key_expansion_loop1.body
  have hlt : i < total := by scalar_tac
  simp only [hlt, ↓reduceIte]
  step*
  apply WP.spec_bind (Pₘ := fun t => wv t = tempSpec nk.val i.val (wv temp))
  · split
    · rename_i h0
      have hq : i.val / nk.val < 11 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
      have hq1 : 1 ≤ i.val / nk.val := (Nat.one_le_div_iff (by omega)).2 hi
      step*
      have hcond : i.val % nk.val = 0 := by rw [← i2_post, h0]; rfl
      have hrot : wv (Array.make 4#usize [i3, i4, i5, i6]) = Aes.rotWord (wv temp) := by
        subst_vars
        apply Vector.ext
        intro j hj
        interval_cases j <;> simp [wv, Aes.rotWord]
      rw [hrot] at temp2_post
      have hrc := rcon_getElem i8.val (by omega)
      rw [getElem!_pos aes.RCON.val i8.val (by simp; omega), ← i9_post,
        show i8.val + 1 = i.val / nk.val by omega] at hrc
      simp only [tempSpec, hcond, ↓reduceIte]
      rw [← temp2_post]
      simp only [Aes.rcon, ← hrc]
      subst t_post
      apply Vector.ext
      intro j hj
      simp only [Aes.xorWord, Vector.getElem_zipWith, wv_getElem _ j hj]
      interval_cases j <;> simp_all [Std.Array.set]
    · rename_i h0
      have hc0 : i.val % nk.val ≠ 0 := by
        intro h; apply h0; apply UScalar.eq_of_val_eq; simp [i2_post, h]
      split
      · rename_i h6
        split
        · rename_i h4
          have hc4 : i.val % nk.val = 4 := by rw [← i2_post, h4]; rfl
          step with sub_word_spec temp as ⟨t, ht⟩
          have h6' : nk.val > 6 := by scalar_tac
          simp [tempSpec, hc4, ht, h6']
        · rename_i h4
          have hc4 : i.val % nk.val ≠ 4 := by
            intro h; apply h4; apply UScalar.eq_of_val_eq; simp [i2_post, h]
          simp only [WP.spec_ok, tempSpec, hc0, ↓reduceIte, hc4, and_false]
      · rename_i h6
        have hc6 : ¬ nk.val > 6 := by scalar_tac
        simp only [WP.spec_ok, tempSpec, hc0, ↓reduceIte, hc6, false_and]
  · intro t ht
    step*
    refine ⟨a, i16, rfl, i16_post, ?_⟩
    have hsz := kpre_size nk.val key i.val hi
    rw [i16_post, kpre_succ _ _ _ hi, kstep_eq]
    intro m hm
    by_cases hmi : m < i.val
    · rw [getD_push_lt _ _ _ _ (by omega), a_post, set_getElem!_ne _ _ _ _ (by omega)]
      exact hw m hmi
    · obtain rfl : m = i.val := by omega
      rw [getD_push_eq _ _ _ _ hsz.symm, a_post, set_getElem!_eq _ _ _ (by scalar_tac),
        ← hw _ (by omega), ← hw _ (by omega), ← i1_post, ← i3_post,
        getElem!_pos w.val i1.val (by scalar_tac), ← temp_post,
        getElem!_pos w.val i3.val (by scalar_tac), ← prev_post, ← ht]
      apply Vector.ext
      intro j hj
      simp only [Aes.xorWord, Vector.getElem_zipWith, wv_getElem _ j hj]
      interval_cases j <;> simp_all

theorem loop1_spec (key : ByteArray) (nk total : Std.Usize) (w : Array (Array Std.U8 4#usize) 60#usize)
    (i : Std.Usize) (htot : total.val ≤ 60) (hrc : total.val ≤ 11 * nk.val) (hi : nk.val ≤ i.val)
    (hit : i.val ≤ total.val)
    (hw : ∀ m < i.val, wv (w.val[m]!) = (kpre nk.val key i.val).getD m zw) :
    aes.key_expansion_loop1 nk total w i ⦃ r =>
      ∀ m < total.val, wv (r.val[m]!) = (kpre nk.val key total.val).getD m zw ⦄ := by
  unfold aes.key_expansion_loop1
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U8 4#usize) 60#usize × Std.Usize) => total.val - x.2.val)
    (fun x => nk.val ≤ x.2.val ∧ x.2.val ≤ total.val ∧
      ∀ m < x.2.val, wv (x.1.val[m]!) = (kpre nk.val key x.2.val).getD m zw)
  · rintro ⟨t, j⟩ ⟨hj1, hj2, ht⟩
    simp only at hj1 hj2 ht ⊢
    by_cases hlt : j.val < total.val
    · apply WP.spec_mono (loop1_body key nk total t j htot hrc hj1 hlt ht)
      rintro _ ⟨w', i', rfl, h1, h2⟩
      simp only
      and_intros <;> omega
    · unfold aes.key_expansion_loop1.body
      have hge : ¬ j < total := by scalar_tac
      simp only [hge, ↓reduceIte, WP.spec_ok]
      have : j.val = total.val := by omega
      rw [← this]; exact ht
  · exact ⟨hi, hit, hw⟩

theorem w0_getD (nk : Nat) (key : Slice Std.U8) (m : Nat) (hm : m < nk) (hk : 4 * nk ≤ key.length) :
    (w0 nk (keyBytes key)).getD m zw =
      Vector.ofFn fun j : Fin 4 => UInt8.ofBitVec (key.val[4 * m + j.val]!).bv := by
  apply Vector.ext
  intro j hj
  have hl : 4 * m + j < key.val.length := by simp at hk ⊢; omega
  simp [w0, Array.getD, hm, keyBytes, ByteArray.get!, hl]

theorem loop0_spec (key : Slice Std.U8) (nk : Std.Usize) (w : Array (Array Std.U8 4#usize) 60#usize)
    (i : Std.Usize) (hnk : nk.val ≤ 8) (hk : 4 * nk.val ≤ key.length) (hi : i.val ≤ nk.val)
    (hw : ∀ m < i.val, wv (w.val[m]!) = (w0 nk.val (keyBytes key)).getD m zw) :
    aes.key_expansion_loop0 key nk w i ⦃ r => r.2.val = nk.val ∧
      ∀ m < nk.val, wv (r.1.val[m]!) = (w0 nk.val (keyBytes key)).getD m zw ⦄ := by
  unfold aes.key_expansion_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U8 4#usize) 60#usize × Std.Usize) => nk.val - x.2.val)
    (fun x => x.2.val ≤ nk.val ∧
      ∀ m < x.2.val, wv (x.1.val[m]!) = (w0 nk.val (keyBytes key)).getD m zw)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.key_expansion_loop0.body
    split
    · rename_i hlt
      have hj8 : j.val < nk.val := by scalar_tac
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro m hm
      rw [i9_post] at hm
      by_cases hmj : m < j.val
      · rw [a_post, set_getElem!_ne _ _ _ _ (by omega)]
        exact ht m hmj
      · obtain rfl : m = j.val := by omega
        rw [a_post, set_getElem!_eq _ _ _ (by scalar_tac), w0_getD _ _ _ hj8 hk]
        apply Vector.ext
        intro c hc
        rw [wv_getElem _ c hc, Vector.getElem_ofFn]
        have hl : 4 * j.val + 3 < key.val.length := by simp only [Slice.length] at hk; omega
        interval_cases c <;> simp_all [getElem!_pos,
          show 4 * j.val < key.val.length by omega, show 4 * j.val + 1 < key.val.length by omega,
          show 4 * j.val + 2 < key.val.length by omega]
    · simp only [WP.spec_ok]
      exact ⟨by scalar_tac, fun m hm => ht m (by scalar_tac)⟩
  · exact ⟨hi, hw⟩

/-- Table 3: the octet length of an AES-128, AES-192 or AES-256 key, with its `Nk` and `Nr`. -/
def Params (len nk nr : Nat) : Prop :=
  (len = 16 ∧ nk = 4 ∧ nr = 10) ∨ (len = 24 ∧ nk = 6 ∧ nr = 12) ∨ (len = 32 ∧ nk = 8 ∧ nr = 14)

@[step] theorem parameters_spec (len : Std.Usize) (h : len.val = 16 ∨ len.val = 24 ∨ len.val = 32) :
    aes.parameters len ⦃ r => Params len.val r.1.val r.2.val ⦄ := by
  unfold aes.parameters
  have e : ∀ c : Std.Usize, len = c ↔ len.val = c.val := fun c => UScalar.eq_equiv len c
  rcases h with h | h | h <;> simp [h, e, Params, massert]

/-- FIPS 197 section 5.2, Algorithm 2: for a 16-, 24- or 32-octet key, `key_expansion` returns
`KEYEXPANSION(key)`'s `4 · (Nr + 1)` words. -/
@[step] theorem key_expansion_spec (key : Slice Std.U8)
    (h : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    aes.key_expansion key ⦃ w => ∃ nk nr, Params key.length nk nr ∧
      ∀ m < 4 * nr + 4, wv (w.val[m]!) = (Aes.keyExpansion nk nr (keyBytes key)).getD m zw ⦄ := by
  unfold aes.key_expansion
  step with parameters_spec (Slice.len key) (by simpa using h) as ⟨nk, nr, hp⟩
  have hl : (Slice.len key).val = key.length := by simp
  rw [hl] at hp
  have hb : nk.val ≤ 8 ∧ 4 * nk.val ≤ key.length ∧ nr.val ≤ 14 ∧ 4 * nr.val + 4 ≤ 60 ∧
      4 * nr.val + 4 ≤ 11 * nk.val ∧ nk.val ≤ 4 * nr.val + 4 := by
    simp only [Params] at hp; omega
  step*
  step with loop0_spec key nk (Array.repeat 60#usize (Array.repeat 4#usize 0#u8)) 0#usize
    hb.1 hb.2.1 (by simp) (by simp) as ⟨w1, i2, hr0, hw0⟩
  step with loop1_spec (keyBytes key) nk total w1 i2 (by scalar_tac) (by scalar_tac)
    (by omega) (by scalar_tac) (by rw [hr0, kpre_nk]; exact hw0) as ⟨w, hw⟩
  refine ⟨nk.val, nr.val, hp, fun m hm => ?_⟩
  rw [keyExpansion_eq]
  have : total.val = 4 * nr.val + 4 := by scalar_tac
  rw [← this] at hm ⊢
  exact hw m hm

theorem set_getElem! {α : Type} [Inhabited α] {n : Std.Usize} (w : Array α n) (i : Std.Usize)
    (x : α) (m : Nat) (h : i.val < n.val) :
    (w.set i x).val[m]! = if m = i.val then x else w.val[m]! := by
  split
  · subst_vars; exact set_getElem!_eq w i x h
  · exact set_getElem!_ne w i x m (by assumption)

/-- Round key `i` holds words `4i` to `4i + 3`, octet `j` from word `j / 4`'s octet `j % 4`. -/
def RkOk (w : Array (Array Std.U8 4#usize) 60#usize) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (i' j : Nat) : Prop :=
  (keys.val[i']!).val[j]! = (w.val[4 * i' + j / 4]!).val[j % 4]!

theorem round_keys_inner (w : Array (Array Std.U8 4#usize) 60#usize)
    (keys : Array (Array Std.U8 16#usize) 15#usize) (i c : Std.Usize) (hi : i.val < 15)
    (hc : c.val ≤ 4)
    (hk : ∀ i' < 15, ∀ j < 16, i' < i.val ∨ (i' = i.val ∧ j < 4 * c.val) → RkOk w keys i' j) :
    aes.round_keys_loop0_loop0 w keys i c ⦃ r =>
      ∀ i' < 15, ∀ j < 16, i' ≤ i.val → RkOk w r i' j ⦄ := by
  unfold aes.round_keys_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U8 16#usize) 15#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ ∀ i' < 15, ∀ j < 16, i' < i.val ∨ (i' = i.val ∧ j < 4 * x.2.val) →
      RkOk w x.1 i' j)
  · rintro ⟨t, c⟩ ⟨hc, ht⟩
    simp only at hc ht ⊢
    unfold aes.round_keys_loop0_loop0.body
    split
    · rename_i hlt
      have hc4 : c.val < 4 := by scalar_tac
      have hwi : 4 * i.val + c.val < 60 := by omega
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro i' hi' j hj hcase
      have hi15 : i.val < (15#usize : Std.Usize).val := by simpa using hi
      have e4 : a4 = a2 := by rw [a4_post, index_mut_back_post]; simp [Std.Array.set]
      have e7 : a7 = a5 := by rw [a7_post, index_mut_back1_post]; simp [Std.Array.set]
      have e10 : a10 = a8 := by rw [a10_post, index_mut_back2_post]; simp [Std.Array.set]
      have ea1 : a1 = t.val[i.val]! := by rw [a1_post, getElem!_pos]
      have hwl : w.val.length = 60 := by simp
      have ha : a = w.val[4 * i.val + c.val]! := by
        rw [a_post, getElem!_pos w.val _ (by omega)]; congr 1; omega
      have ha3 : a3 = w.val[4 * i.val + c.val]! := by
        rw [a3_post, getElem!_pos w.val _ (by omega)]; congr 1; omega
      have ha6 : a6 = w.val[4 * i.val + c.val]! := by
        rw [a6_post, getElem!_pos w.val _ (by omega)]; congr 1; omega
      have ha9 : a9 = w.val[4 * i.val + c.val]! := by
        rw [a9_post, getElem!_pos w.val _ (by omega)]; congr 1; omega
      subst ha ha3 ha6 ha9
      simp only [RkOk]
      rw [index_mut_back3_post, set_getElem! _ _ _ _ hi15, a11_post, e10, a8_post, e7, a5_post,
        e4, a2_post, ea1]
      split
      · subst i'
        have h16 : (16#usize : Std.Usize).val = 16 := rfl
        rw [set_getElem! _ i13 i12 j (by rw [h16]; omega), set_getElem! _ i10 i9 j (by rw [h16]; omega),
          set_getElem! _ i7 i6 j (by rw [h16]; omega), set_getElem! _ i4 i3 j (by rw [h16]; omega)]
        split
        · rw [show j / 4 = c.val by omega, show j % 4 = 3 by omega, i12_post,
            getElem!_pos _ 3 (by simp)]
        split
        · rw [show j / 4 = c.val by omega, show j % 4 = 2 by omega, i9_post,
            getElem!_pos _ 2 (by simp)]
        split
        · rw [show j / 4 = c.val by omega, show j % 4 = 1 by omega, i6_post,
            getElem!_pos _ 1 (by simp)]
        split
        · rw [show j / 4 = c.val by omega, show j % 4 = 0 by omega, i3_post,
            getElem!_pos _ 0 (by simp)]
        · exact ht i.val hi j hj (Or.inr ⟨rfl, by omega⟩)
      · rename_i hne
        rw [index_mut_back2_post, set_getElem! _ _ _ _ hi15, index_mut_back1_post,
          set_getElem! _ _ _ _ hi15, index_mut_back_post, set_getElem! _ _ _ _ hi15]
        simp only [hne, ↓reduceIte]
        exact ht i' hi' j hj (by omega)
    · simp only [WP.spec_ok]
      intro i' hi' j hj hle
      exact ht i' hi' j hj (by scalar_tac)
  · exact ⟨hc, hk⟩

theorem max_round_keys_val : aes.MAX_ROUND_KEYS.val = 15 := by unfold aes.MAX_ROUND_KEYS; rfl

theorem round_keys_outer (w : Array (Array Std.U8 4#usize) 60#usize)
    (keys : Array (Array Std.U8 16#usize) 15#usize) (i : Std.Usize) (hi : i.val ≤ 15)
    (hk : ∀ i' < i.val, ∀ j < 16, RkOk w keys i' j) :
    aes.round_keys_loop0 w keys i ⦃ r => ∀ i' < 15, ∀ j < 16, RkOk w r i' j ⦄ := by
  unfold aes.round_keys_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U8 16#usize) 15#usize × Std.Usize) => 15 - x.2.val)
    (fun x => x.2.val ≤ 15 ∧ ∀ i' < x.2.val, ∀ j < 16, RkOk w x.1 i' j)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.round_keys_loop0.body
    split
    · rename_i hlt
      have hj15 : j.val < 15 := by rw [← max_round_keys_val]; scalar_tac
      step with round_keys_inner w t j 0#usize hj15 (by simp)
        (fun i' hi' j' hj' h => ht i' (by simp at h; omega) j' hj') as ⟨t1, ht1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      intro i' hi' j' hj'
      exact ht1 i' (by omega) j' hj' (by omega)
    · rename_i hge
      have hj15 : j.val = 15 := by
        have : ¬ j.val < 15 := by rw [← max_round_keys_val]; scalar_tac
        omega
      simp only [WP.spec_ok]
      intro i' hi' j' hj'
      exact ht i' (by omega) j' hj'
  · exact ⟨hi, hk⟩

@[step] theorem round_keys_spec (w : Array (Array Std.U8 4#usize) 60#usize) :
    aes.round_keys w ⦃ r => ∀ i' < 15, ∀ j < 16, RkOk w r i' j ⦄ := by
  unfold aes.round_keys
  exact round_keys_outer w _ 0#usize (by simp) (by simp)

theorem holds_congr (q : Array Std.U64 8#usize) (B B' : Nat → Aes.State) (h : Holds q B)
    (hB : ∀ k < 4, B k = B' k) : Holds q B' := by
  intro k hk i hi b hb
  rw [← hB k hk]
  exact h k hk i hi b hb

theorem sv_roundKey (w : Array (Array Std.U8 4#usize) 60#usize) (r : Array (Array Std.U8 16#usize) 15#usize)
    (W : Array Aes.Word) (nr : Nat) (hnr : nr ≤ 14)
    (hw : ∀ m < 4 * nr + 4, wv (w.val[m]!) = W.getD m zw)
    (hr : ∀ i' < 15, ∀ j < 16, RkOk w r i' j) (i : Nat) (hi : i ≤ nr) :
    sv (r.val[i]!) = roundKey W i := by
  apply Vector.ext
  intro j hj
  rw [sv_getElem _ j hj]
  simp only [roundKey, Aes.ofColumns, Vector.getElem_ofFn]
  rw [← hw _ (by omega), wv_getElem _ _ (by omega), ← getElem!_pos, ← getElem!_pos]
  have := hr i (by omega) j hj
  simp only [RkOk] at this
  rw [this]

theorem blocksOf_rep (a : Array Std.U8 16#usize) (k : Nat) (hk : k < 4) :
    blocksOf (Array.make 4#usize [a, a, a, a]) k = sv a := by
  simp only [blocksOf]
  interval_cases k <;> rfl

theorem sliced_loop (rounds : Std.Usize) (keys : Array (Array Std.U8 16#usize) 15#usize)
    (sliced : Array (Array Std.U64 8#usize) 15#usize) (i : Std.Usize) (hr : rounds.val ≤ 14)
    (hi : i.val ≤ rounds.val + 1)
    (hs : ∀ i' < i.val, Holds (sliced.val[i']!) (fun _ => sv (keys.val[i']!))) :
    aes.sliced_schedule_loop rounds keys sliced i ⦃ r =>
      ∀ i' ≤ rounds.val, Holds (r.val[i']!) (fun _ => sv (keys.val[i']!)) ⦄ := by
  unfold aes.sliced_schedule_loop
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U64 8#usize) 15#usize × Std.Usize) => rounds.val + 1 - x.2.val)
    (fun x => x.2.val ≤ rounds.val + 1 ∧
      ∀ i' < x.2.val, Holds (x.1.val[i']!) (fun _ => sv (keys.val[i']!)))
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.sliced_schedule_loop.body
    split
    · rename_i hle
      have hj15 : j.val < 15 := by scalar_tac
      step as ⟨a, ha⟩
      step with pack_spec (Array.make 4#usize [a, a, a, a]) as ⟨q, hq⟩
      step as ⟨t1, ht1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro i' hi'
      have h15 : j.val < (15#usize : Std.Usize).val := hj15
      rw [ht1, set_getElem! _ _ _ _ h15]
      split
      · subst i'
        apply holds_congr q _ _ hq
        intro k hk
        rw [blocksOf_rep a k hk, ha, getElem!_pos]
      · exact ht i' (by scalar_tac)
    · simp only [WP.spec_ok]
      intro i' hi'
      exact ht i' (by scalar_tac)
  · exact ⟨hi, hs⟩

theorem params_unique (len nk nr nk' nr' : Nat) (h : Params len nk nr) (h' : Params len nk' nr') :
    nk = nk' ∧ nr = nr' := by
  simp only [Params] at h h'
  omega

/-- The bitsliced schedule: for a key of `Nk` words and `Nr` rounds, `sliced_schedule` holds round
key `i` of `KEYEXPANSION(key)` in all four block positions, for `i` from 0 to `Nr`. -/
@[step] theorem sliced_schedule_spec (key : Slice Std.U8) (nk nr : Nat) (hp : Params key.length nk nr)
    (rounds : Std.Usize) (hr : rounds.val = nr) :
    aes.sliced_schedule key rounds ⦃ s => KeysHold s (Aes.keyExpansion nk nr (keyBytes key)) nr ⦄ := by
  unfold aes.sliced_schedule
  have hlen : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
    simp only [Params] at hp; omega
  step with key_expansion_spec key hlen as ⟨w, nk', nr', hp', hw⟩
  obtain ⟨rfl, rfl⟩ := params_unique _ _ _ _ _ hp hp'
  have hnr : nr ≤ 14 := by simp only [Params] at hp; omega
  step with round_keys_spec w as ⟨keys, hk⟩
  step*
  step with sliced_loop rounds keys _ 0#usize (by omega) (by simp) (by simp) as ⟨s, hs⟩
  step*
  intro i hi
  have := hs i (by omega)
  rw [sv_roundKey w keys _ nr hnr hw hk i hi] at this
  exact this

/-- A portable `Aes` running `Nr` rounds with the schedule `W` sliced. -/
def PortableAes (c : aes.Aes) (nr : Nat) (W : Array Aes.Word) : Prop :=
  c.rounds.val = nr ∧ ∃ s, c.schedule = aes.Schedule.Portable s ∧ KeysHold s W nr

/-- `Aes::new` on the portable backend expands a 16-, 24- or 32-octet key with Algorithm 2. -/
@[step] theorem new_portable_spec (key : Slice Std.U8)
    (h : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    aes.Aes.new key aes.Backend.Portable ⦃ c => ∃ nk nr, Params key.length nk nr ∧
      PortableAes c nr (Aes.keyExpansion nk nr (keyBytes key)) ⦄ := by
  unfold aes.Aes.new
  step with parameters_spec (Slice.len key) (by simpa using h) as ⟨nk, nr, hp⟩
  have hl : (Slice.len key).val = key.length := by simp
  rw [hl] at hp
  step with sliced_schedule_spec key nk.val nr.val hp nr rfl as ⟨s, hs⟩
  exact ⟨nk.val, nr.val, hp, rfl, s, rfl, hs⟩

/-- FIPS 197 section 5.1: the portable `encrypt4` runs `CIPHER()` on each of four blocks. -/
@[step] theorem encrypt4_portable_spec (c : aes.Aes) (nr : Nat) (W : Array Aes.Word)
    (hc : PortableAes c nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (blocks : Array (Array Std.U8 16#usize) 4#usize) :
    aes.Aes.encrypt4 c blocks ⦃ r => ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) nr W ⦄ := by
  obtain ⟨hr, s, hs, hk⟩ := hc
  unfold aes.Aes.encrypt4
  rw [hs]
  simp only
  step with pack_spec blocks as ⟨q, hq⟩
  rw [← hr] at hk hnr
  step with encrypt_spec s W c.rounds hnr hk q _ hq as ⟨q1, hq1⟩
  step with unpack_spec q1 _ hq1 as ⟨r, hr'⟩
  step*

/-- FIPS 197 section 5.1: the portable `encrypt1` runs `CIPHER()` on one block. -/
@[step] theorem encrypt1_portable_spec (c : aes.Aes) (nr : Nat) (W : Array Aes.Word)
    (hc : PortableAes c nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (block : Array Std.U8 16#usize) :
    aes.Aes.encrypt1 c block ⦃ r => sv r = Aes.cipher (sv block) nr W ⦄ := by
  obtain ⟨hr, s, hs, hk⟩ := hc
  unfold aes.Aes.encrypt1
  rw [hs]
  simp only
  step with encrypt4_portable_spec c nr W ⟨hr, s, hs, hk⟩ hnr as ⟨r, hr'⟩
  step as ⟨b, hb⟩
  step*
  have := hr' 0 (by omega)
  simp only [blocksOf] at this
  rw [hb, ← getElem!_pos, this]
  rfl

end AesGcm.AesKey
