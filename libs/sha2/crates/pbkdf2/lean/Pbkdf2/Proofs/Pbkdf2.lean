import Pbkdf2.Funs
import Sha2Hmac.Proofs.Common
import Sha2.Spec.Pbkdf2

/-!
# PBKDF2 over any lawful hash

`uL`, `fL` and `bL` are RFC 8018 section 5.2's `U_j`, `F (P, S, c, i)` and `T_1 || … || T_l` on
byte lists, and `pbkdf2_eq` restates the specification's `pbkdf2` through them. The Rust takes the
PRF keyed with `P` and that PRF after `S` (`salted`), so scrypt can absorb a salt in pieces:
`HAbs K [] prf` and `HAbs K S salted`. The extraction calls sha2-hmac's HMAC by name, so sha2-hmac's
HMAC theorems apply to it.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec Sha2Hmac Sha2Hmac.HmacP Sha2Hmac.Common

namespace Pbkdf2.Pbkdf2P

/-- `INT (i)` on byte lists. -/
def int32L (i : Nat) : List UInt8 :=
  [UInt8.ofNat (i / 2 ^ 24), UInt8.ofNat (i / 2 ^ 16), UInt8.ofNat (i / 2 ^ 8), UInt8.ofNat i]

/-- `(T, U_{j+1})` of step 3 after `j + 1` terms, `T = U_1 ⊕ … ⊕ U_{j+1}`. -/
def tu (Hs : Sha2.Spec.HashFunction) (K S : List UInt8) (i : Nat) : Nat → List UInt8 × List UInt8
  | 0 => (hmacL Hs K (S ++ int32L i), hmacL Hs K (S ++ int32L i))
  | j + 1 =>
    let U := hmacL Hs K (tu Hs K S i j).2
    (List.zipWith (· ^^^ ·) (tu Hs K S i j).1 U, U)

/-- `F (P, S, c, i)` on byte lists. -/
def fL (Hs : Sha2.Spec.HashFunction) (K S : List UInt8) (c i : Nat) : List UInt8 :=
  (tu Hs K S i (c - 1)).1

/-- `T_1 || … || T_n` on byte lists. -/
def bL (Hs : Sha2.Spec.HashFunction) (K S : List UInt8) (c : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => bL Hs K S c n ++ fL Hs K S c (n + 1)

section Model
variable (Hs : Sha2.Spec.HashFunction) (K S : List UInt8)

theorem int32_eq (i : Nat) : Pbkdf2.int32 i = Model.bytes (int32L i) := rfl

theorem F_fold (hL : Hs.L ≤ Hs.B) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
    (i n : Nat) :
    (List.range n).foldl
      (fun (acc : ByteArray × ByteArray) _ =>
        let U := hmac Hs (Model.bytes K) acc.2
        (xorBytes acc.1 U, U))
      (Model.bytes (tu Hs K S i 0).1, Model.bytes (tu Hs K S i 0).2) =
      (Model.bytes (tu Hs K S i n).1, Model.bytes (tu Hs K S i n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    dsimp only [List.foldl_cons, List.foldl_nil]
    rw [hmac_eq Hs hL hHL, Model.xorBytes_bytes]
    rfl

theorem F_eq (hL : Hs.L ≤ Hs.B) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (c i : Nat) :
    Pbkdf2.F Hs (Model.bytes K) (Model.bytes S) c i = Model.bytes (fL Hs K S c i) := by
  unfold Pbkdf2.F
  rw [int32_eq, ← bytes_append, hmac_eq Hs hL hHL]
  exact congrArg Prod.fst (F_fold Hs K S hL hHL i (c - 1))

theorem blocks_eq (hL : Hs.L ≤ Hs.B) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
    (c n : Nat) :
    Pbkdf2.blocks Hs (Model.bytes K) (Model.bytes S) c n = Model.bytes (bL Hs K S c n) := by
  unfold Pbkdf2.blocks
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    dsimp only [List.foldl_cons, List.foldl_nil]
    rw [F_eq Hs K S hL hHL, bL, bytes_append]

theorem tu_len (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (i j : Nat) :
    (tu Hs K S i j).1.length = Hs.L ∧ (tu Hs K S i j).2.length = Hs.L := by
  induction j with
  | zero => simp only [tu, hmacL, hl_len Hs hHL, and_self]
  | succ j ih =>
    simp only [tu, List.length_zipWith, hmacL, hl_len Hs hHL, ih.1, min_self, and_self]

theorem fL_len (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (c i : Nat) :
    (fL Hs K S c i).length = Hs.L := (tu_len Hs K S hHL i (c - 1)).1

theorem bL_len (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (c n : Nat) :
    (bL Hs K S c n).length = n * Hs.L := by
  induction n with
  | zero => simp [bL]
  | succ n ih => rw [bL, List.length_append, ih, fL_len Hs K S hHL, Nat.succ_mul]

theorem bL_add (c n k : Nat) : ∃ X, bL Hs K S c (n + k) = bL Hs K S c n ++ X := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨X, hX⟩ := ih
    exact ⟨X ++ fL Hs K S c (n + k + 1), by rw [← Nat.add_assoc, bL, hX, List.append_assoc]⟩

theorem take_bL (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L) (c n d Lo : Nat) (hnd : n ≤ d)
    (hn : Lo ≤ n * Hs.L) : (bL Hs K S c d).take Lo = (bL Hs K S c n).take Lo := by
  obtain ⟨X, hX⟩ := bL_add Hs K S c n (d - n)
  rw [show d = n + (d - n) by omega, hX,
    List.take_append_of_le_length (by rw [bL_len Hs K S hHL]; exact hn)]

/-- `pbkdf2` through the byte-list model: the first `dkLen` bytes of `T_1 || … || T_l`. -/
theorem pbkdf2_eq (hL : Hs.L ≤ Hs.B) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
    (c dkLen : Nat) :
    Pbkdf2.pbkdf2 Hs (Model.bytes K) (Model.bytes S) c dkLen =
      if dkLen > (2 ^ 32 - 1) * Hs.L then none
      else some (Model.bytes ((bL Hs K S c ((dkLen + Hs.L - 1) / Hs.L)).take dkLen)) := by
  unfold Pbkdf2.pbkdf2
  split
  · rfl
  · dsimp only; rw [blocks_eq Hs K S hL hHL, extract_bytes]

end Model

open sha2_hmac in
theorem min_spec (a b : Std.Usize) : pbkdf2.min a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold pbkdf2.min
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem wipe_bytes_spec (s : Slice Std.U8) : pbkdf2.wipe.wipe_bytes s ⦃ _ => True ⦄ := by
  unfold pbkdf2.wipe.wipe_bytes
  step*

theorem wipe_frames_spec : pbkdf2.wipe.wipe_frames ⦃ _ => True ⦄ := by
  simp [pbkdf2.wipe.wipe_frames, WP.spec_ok]

attribute [local step] min_spec wipe_bytes_spec wipe_frames_spec

theorem ite_t {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

theorem ite_f {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

theorem getElem!_set_u8 (l : List Std.U8) (i j : Nat) (x : Std.U8) (hi : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj, List.getElem!_eq_getElem?_getD, Ne.symm hj]

open sha2_hmac in
/-- `xor_into` xors `u` into `t` over their common length and keeps the rest of `t`. -/
theorem xor_into_spec (t u : Slice Std.U8) :
    pbkdf2.xor_into t u ⦃ t' => t'.length = t.length ∧
      ∀ j < t.length, t'.val[j]! = if j < u.length then t.val[j]! ^^^ u.val[j]! else t.val[j]! ⦄ := by
  unfold pbkdf2.xor_into pbkdf2.xor_into_loop
  step as ⟨len, hlen⟩
  simp only [Slice.len_val] at hlen
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Std.Usize) => len.val - x.2.val)
    (fun x => x.2.val ≤ len.val ∧ x.1.length = t.length ∧
      ∀ j < t.length, x.1.val[j]! = if j < x.2.val then t.val[j]! ^^^ u.val[j]! else t.val[j]!)
  · rintro ⟨t1, i⟩ ⟨hi, ht1, hj⟩
    simp only at hi ht1 hj ⊢
    unfold pbkdf2.xor_into_loop.body
    split
    case isTrue hlt =>
      have hlt' : i.val < len.val := hlt
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨t2, ht2⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by rw [ht2]; simp [ht1], ?_, by omega⟩
      intro j hjt
      have hit : i.val < t1.val.length := by have : t1.val.length = t1.length := rfl; omega
      rw [ht2, Slice.set_val_eq, getElem!_set_u8 _ _ _ _ hit, hi2]
      by_cases hji : j = i.val
      · subst hji
        have hb' : b = t1.val[i.val]! := by
          rw [hb, getElem!_pos t1.val i.val hit]
        have hti := hj _ hjt
        rw [ite_f (by omega)] at hti
        rw [ite_t rfl, ite_t (by omega), UScalar.eq_of_val_eq hc, hb', ha, hti,
          getElem!_pos u.val i.val (by have : u.val.length = u.length := rfl; omega)]
      · rw [ite_f hji, hj _ hjt]
        by_cases hjl : j < i.val
        · rw [ite_t hjl, ite_t (by omega)]
        · rw [ite_f hjl, ite_f (by omega)]
    case isFalse hge =>
      rw [WP.spec_ok]
      have hge' : len.val ≤ i.val := by have := hge; scalar_tac
      refine ⟨ht1, fun j hjt => ?_⟩
      rw [hj _ hjt]
      by_cases hju : j < u.length
      · rw [ite_t (by omega), ite_t hju]
      · rw [ite_f (by omega), ite_f hju]
  · exact ⟨by simp, rfl, fun j _ => by simp⟩

/-- On equal lengths, `xor_into` gives the bytewise xor. -/
theorem xor_into_eq (t u t' : Slice Std.U8) (h : t.length = u.length) (h1 : t'.length = t.length)
    (h2 : ∀ j < t.length, t'.val[j]! = if j < u.length then t.val[j]! ^^^ u.val[j]! else t.val[j]!) :
    t'.val.map w8 = List.zipWith (· ^^^ ·) (t.val.map w8) (u.val.map w8) := by
  have ht : t.val.length = t.length := rfl
  have hu : u.val.length = u.length := rfl
  have ht' : t'.val.length = t'.length := rfl
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_zipWith]
    have hj : j < t.length := by simp at hj1; omega
    have := h2 j hj
    rw [ite_t (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
      getElem!_pos _ _ (by omega)] at this
    rw [this, HmacP.w8_xor]

theorem hmacL_len (Hs : Sha2.Spec.HashFunction) (hHL : ∀ l, (Hs.hash (Model.bytes l)).size = Hs.L)
    (K m : List UInt8) : (hmacL Hs K m).length = Hs.L := by
  simp only [hmacL, hl_len Hs hHL]

theorem int32_be (x : Std.U32) :
    (x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)).map w8 = int32L x.val := by
  rw [be_bytes_w8 x 4 (by simp)]
  simp [Model.beBytes, int32L, List.range_succ]

section Rust
variable {H D S : Type} {inst : sha2_hmac.hash.HashFunction H D S} {Hs : Sha2.Spec.HashFunction}
  {Abs : List Std.U8 → H → Prop} {KS : List Std.U8 → S → Prop} {dv : D → List Std.U8}

open sha2_hmac in
theorem block_loop_spec (law : Lawful inst Hs Abs KS dv) (K Sl : List Std.U8)
    (prf : sha2_hmac.hmac.Hmac H D S) (hp : HAbs Hs Abs KS K [] prf) (c : Std.U32) (i : Nat)
    (u t : D) (hul : (dv u).length = Hs.L) (htl : (dv t).length = Hs.L)
    (hu : (dv u).map w8 = (tu Hs (K.map w8) (Sl.map w8) i 0).2)
    (ht : (dv t).map w8 = (tu Hs (K.map w8) (Sl.map w8) i 0).1) :
    pbkdf2.block_loop inst prf c u t 1#u32 ⦃ r =>
      (dv r.2).length = Hs.L ∧ (dv r.2).map w8 = fL Hs (K.map w8) (Sl.map w8) c.val i ⦄ := by
  have hL64 := law.hL64
  have href := law.as_ref
  have hmut := law.as_mut
  unfold pbkdf2.block_loop
  apply loop.spec_decr_nat (fun (x : D × D × Std.U32) => c.val - x.2.2.val)
    (fun x => ∃ n, x.2.2.val = n + 1 ∧ (n + 1 ≤ c.val ∨ n = 0) ∧ (dv x.1).length = Hs.L ∧
      (dv x.2.1).length = Hs.L ∧ (dv x.1).map w8 = (tu Hs (K.map w8) (Sl.map w8) i n).2 ∧
      (dv x.2.1).map w8 = (tu Hs (K.map w8) (Sl.map w8) i n).1)
  · rintro ⟨u0, t0, j⟩ ⟨n, hj, hn, hu0l, ht0l, hu0, ht0⟩
    simp only at hj hn hu0l ht0l hu0 ht0 ⊢
    unfold pbkdf2.block_loop.body
    split
    case isTrue hlt =>
      have hlt' : j.val < c.val := hlt
      step with clone_spec law K [] prf hp as ⟨next, hnx⟩
      step with href u0 as ⟨s, hs⟩
      have hsl : s.length = Hs.L := by rw [Slice.length, hs, hu0l]
      step with update_unwiped_spec law K [] next s hnx (by rw [List.length_nil, hsl]; omega) as ⟨next1, hn1⟩
      step with finalize_unwiped_spec law K ([] ++ s.val) next1 hn1 (by
        rw [List.nil_append]; have : s.val.length = s.length := rfl; omega) as ⟨u1, hu1⟩
      have hu1l : (dv u1).length = Hs.L := by
        rw [← List.length_map (f := w8), hu1, hmacL_len Hs law.hHL]
      step with hmut t0 as ⟨s1, back, hs1, hback⟩
      step with href u1 as ⟨s2, hs2⟩
      step with xor_into_spec s1 s2 as ⟨s3, hs3l, hs3⟩
      have hs1l : s1.length = Hs.L := by rw [Slice.length, hs1, ht0l]
      have hs2l : s2.length = Hs.L := by rw [Slice.length, hs2, hu1l]
      have hx := xor_into_eq s1 s2 s3 (by omega) hs3l hs3
      step with hmut u1 as ⟨s4, back4, _, _⟩
      step
      have hj1m : j.val + 1 ≤ Std.U32.max := by have := c.hmax; scalar_tac
      step as ⟨j1, hj1⟩
      have hb := hback s3 (by rw [hs3l, Slice.length, hs1])
      refine ⟨⟨n + 1, by omega, Or.inl (by omega), hu1l, by rw [hb]; exact hs3l.trans hs1l, ?_, ?_⟩,
        by omega⟩
      · rw [hu1, List.nil_append, hs, hu0]; rfl
      · rw [hb, hx, hs1, hs2, ht0, hu1, List.nil_append, hs, hu0]; rfl
    case isFalse hge =>
      rw [WP.spec_ok]
      have hge' : ¬ j.val < c.val := hge
      have hnc : n = c.val - 1 := by omega
      refine ⟨ht0l, ?_⟩
      rw [ht0, fL, hnc]
  · exact ⟨0, rfl, Or.inr rfl, hul, htl, hu, ht⟩

/-- `Hmac::chain`'s loop on `(U, T)` is `tu` on `(T, U)`. -/
theorem iterL_tu (Hs : Sha2.Spec.HashFunction) (K S : List UInt8) (i n : Nat) :
    iterL (hmacL Hs K) n ((tu Hs K S i 0).2, (tu Hs K S i 0).1) =
      ((tu Hs K S i n).2, (tu Hs K S i n).1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterL, ih]; rfl

open sha2_hmac in
/-- `block` is `F (P, S, c, i)`: `prf` is HMAC keyed with `P` and `salted` that HMAC after `S`.
For `c = 0` it returns `U_1`, as `F` does. `Hmac::chain` runs the iterations after the first when
the hash has a fused chain, and the loop here runs them otherwise. -/
theorem block_spec (law : Lawful inst Hs Abs KS dv) (K Sl : List Std.U8)
    (prf salted : sha2_hmac.hmac.Hmac H D S) (hp : HAbs Hs Abs KS K [] prf)
    (hs : HAbs Hs Abs KS K Sl salted) (hS : Sl.length < 2 ^ 62) (c index : Std.U32) :
    pbkdf2.block inst prf salted c index ⦃ t =>
      (dv t).length = Hs.L ∧ (dv t).map w8 = fL Hs (K.map w8) (Sl.map w8) c.val index.val ⦄ := by
  have hmut := law.as_mut
  unfold pbkdf2.block
  step with clone_spec law K Sl salted hs as ⟨first, hf⟩
  step as ⟨a, ha⟩
  step as ⟨sa, hsa⟩
  have hsav : sa.val = a.val := by rw [hsa, Array.val_to_slice]
  have hsal : sa.val.length = 4 := by rw [hsav]; simp
  step with update_unwiped_spec law K Sl first sa hf (by rw [Slice.length, hsal]; omega) as ⟨first1, hf1⟩
  step with finalize_unwiped_spec law K (Sl ++ sa.val) first1 hf1 (by simp [hsal]; omega) as ⟨u, hu⟩
  have hu' : (dv u).map w8 = (tu Hs (K.map w8) (Sl.map w8) index.val 0).2 := by
    rw [hu, List.map_append, hsav, ha, int32_be]; rfl
  have hul : (dv u).length = Hs.L := by
    rw [← List.length_map (f := w8), hu, hmacL_len Hs law.hHL]
  have hloop : ∀ u1 t1 : D, dv u1 = dv u → dv t1 = dv u → (do
      let (u2, t2) ← pbkdf2.block_loop inst prf c u1 t1 1#u32
      let (s1, _) ← inst.coreconvertAsMutSelf_DigestSliceU8Inst.as_mut u2
      let _ ← pbkdf2.wipe.wipe_bytes s1
      ok t2) ⦃ t =>
        (dv t).length = Hs.L ∧ (dv t).map w8 = fL Hs (K.map w8) (Sl.map w8) c.val index.val ⦄ := by
    intro u1 t1 e1 e2
    step with block_loop_spec law K Sl prf hp c index.val u1 t1 (by rw [e1, hul])
      (by rw [e2, hul]) (by rw [e1, hu']) (by rw [e2, hu']; rfl) as ⟨u2, t, ht1, ht2⟩
    step with hmut u2 as ⟨s1, back, _, _⟩
    step
    exact ⟨ht1, ht2⟩
  split
  · rename_i hc
    step as ⟨i, hi⟩
    step with chain_spec law K prf hp u u i hul hul as ⟨r, h2l, h3l, htrue, hfalse⟩
    obtain ⟨b, u2, u3⟩ := r
    cases b
    · obtain ⟨r2, r3⟩ := hfalse rfl
      simp
      exact hloop u2 u3 r2 r3
    · simp
      step with hmut u2 as ⟨s1, back, _, _⟩
      step
      refine ⟨h3l, ?_⟩
      have e : ((dv u2).map w8, (dv u3).map w8) = iterL (hmacL Hs (K.map w8)) i.val
          ((tu Hs (K.map w8) (Sl.map w8) index.val 0).2,
            (tu Hs (K.map w8) (Sl.map w8) index.val 0).1) := by
        rw [htrue rfl, hu']; rfl
      rw [iterL_tu] at e
      rw [fL, show c.val - 1 = i.val by scalar_tac]
      exact congrArg Prod.snd e
  · simp
    exact hloop u u rfl rfl

theorem usize_lt_64 (x : Std.Usize) : x.val < 2 ^ UScalarTy.U64.numBits := by
  have hbits : x.val < 2 ^ UScalarTy.Usize.numBits := x.hBounds
  have hn : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
    simp only [UScalarTy.numBits]; exact System.Platform.numBits_eq
  simp only [UScalarTy.U64_numBits_eq]
  rcases hn with hn | hn <;> rw [hn] at hbits <;> omega

open sha2_hmac in
theorem max_blocks_spec : pbkdf2.PBKDF2_MAX_BLOCKS ⦃ m => m.val = 2 ^ 32 - 1 ⦄ := by
  unfold pbkdf2.PBKDF2_MAX_BLOCKS
  step*

open sha2_hmac in
/-- `length_accepted` is step 1's test, `dkLen ≤ (2^32 - 1) * hLen`. -/
theorem length_accepted_spec (law : Lawful inst Hs Abs KS dv) (len : Std.Usize) :
    pbkdf2.length_accepted inst len ⦃ b => b = decide (len.val ≤ (2 ^ 32 - 1) * Hs.L) ⦄ := by
  have hol := law.output_len
  have hL64 := law.hL64
  have hL : Hs.L ≤ 64 := law.hL64
  unfold pbkdf2.length_accepted
  step as ⟨i, hi⟩
  step with hol as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with max_blocks_spec as ⟨i3, hi3⟩
  have h2 : i2.val = Hs.L := by
    rw [hi2, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hi1]; simp; omega), hi1]
  have hm : i3.val * i2.val ≤ Std.U64.max := by
    rw [hi3, h2, Std.U64.max_eq]
    have : (2 ^ 32 - 1) * Hs.L ≤ (2 ^ 32 - 1) * 64 := Nat.mul_le_mul_left _ hL
    omega
  step as ⟨i4, hi4⟩
  have hiv : i.val = len.val := by
    rw [hi, UScalar.cast_val_mod_pow_of_inBounds_eq]
    exact usize_lt_64 len
  simp only [UScalar.le_equiv, hiv, hi4, hi3, h2]

open sha2_hmac in
/-- The derive loop from block `0` fills `okm` with the first `okm.length` bytes of
`T_1 || … || T_l`. -/
theorem derive_loop_spec (law : Lawful inst Hs Abs KS dv) (K Sl : List Std.U8)
    (prf salted : sha2_hmac.hmac.Hmac H D S) (hp : HAbs Hs Abs KS K [] prf)
    (hs : HAbs Hs Abs KS K Sl salted) (hS : Sl.length < 2 ^ 62) (c : Std.U32)
    (okm : Slice Std.U8) (hLo : okm.length ≤ (2 ^ 32 - 1) * Hs.L) :
    pbkdf2.derive_loop inst prf salted c okm 0#u64 0#usize ⦃ res =>
      res.length = okm.length ∧ res.val.map w8 =
        (bL Hs (K.map w8) (Sl.map w8) c.val ((okm.length + Hs.L - 1) / Hs.L)).take okm.length ⦄ := by
  have hL0 := law.hL0
  have hL64 := law.hL64
  have href := law.as_ref
  have hmut := law.as_mut
  have hol := law.output_len
  unfold pbkdf2.derive_loop
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Std.U64 × Std.Usize) =>
      okm.length - x.2.2.val)
    (fun x => ∃ n, x.2.1.val = n ∧ x.2.2.val = min (n * Hs.L) okm.length ∧
      x.1.length = okm.length ∧
      Hide ((x.1.val.take x.2.2.val).map w8 =
        (bL Hs (K.map w8) (Sl.map w8) c.val n).take x.2.2.val))
  · rintro ⟨o, idx, off⟩ ⟨n, hn, hoff, hol', hpre⟩
    simp only at hn hoff hol' hpre ⊢
    unfold pbkdf2.derive_loop.body
    dsimp only
    split
    case isTrue hlt =>
      have hlt' : off.val < o.length := by scalar_tac
      have hoffn : off.val = n * Hs.L := by omega
      have hnL : n * Hs.L < okm.length := by omega
      have hnmax : n < 2 ^ 32 - 1 := Nat.lt_of_mul_lt_mul_right (a := Hs.L) (by omega)
      clear hoff
      step with max_blocks_spec as ⟨i1, hi1⟩
      step
      step as ⟨idx1, hidx1⟩
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = n + 1 := by
        rw [hi2, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hidx1, hn]; simp; omega),
          hidx1, hn]
      step with block_spec law K Sl prf salted hp hs hS c i2 as ⟨blk, hbl, hbv⟩
      step as ⟨i4, hi4⟩
      step with hol as ⟨i5, hi5⟩
      step as ⟨take, htake⟩
      have hi4v : i4.val = okm.length - off.val := by rw [hi4]; simp only [Slice.len_val]; omega
      have htk : take.val = min Hs.L (okm.length - off.val) := by rw [htake, hi5, hi4v]
      have hom : off.val + take.val ≤ o.length := by omega
      step as ⟨i6, hi6⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := off, «end» := i6 } o (by simp only [UScalar.le_equiv]; omega)
        (by simp only; omega) as ⟨sd, back, hsd1, hsd2, hback⟩
      step with href blk as ⟨s1, hs1⟩
      step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := take } s1 (by simp only [Slice.length, hs1, hbl]; omega) as ⟨s2, hs21, hs22⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ sd s2
        (by rw [hsd2, hs22]; omega) as ⟨s3, hs3⟩
      step with hmut blk as ⟨s4, back4, _, _⟩
      step
      have hs3v : s3.val = (dv blk).take take.val := by
        rw [hs3, hs21, hs1, List.slice, List.drop_zero, Nat.sub_zero]
      have hs3l : s3.val.length = take.val := by rw [hs3v, List.length_take, hbl]; omega
      have hbln : (bL Hs (K.map w8) (Sl.map w8) c.val n).length = off.val := by
        rw [bL_len Hs _ _ law.hHL, hoffn]
      have hidx1v : idx1.val = n + 1 := by rw [hidx1, hn]
      rw [hidx1v]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hi6, htk, Nat.succ_mul]
        omega
      · rw [hback s3]
        simp only [Slice.length, Slice.setSlice!_val, List.length_setSlice!]
        exact hol'
      · rw [Hide] at hpre ⊢
        rw [hback s3, Slice.setSlice!_val, hi6, ← hs3l,
          setSlice_take o.val s3.val off.val (by have : o.val.length = o.length := rfl; omega),
          List.map_append, hpre, List.take_of_length_le (le_of_eq hbln), bL, ← hbln,
          List.take_append, hs3v, List.map_take, hbv, hi2v,
          List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.length_take, hbl, Nat.min_eq_left (by omega : take.val ≤ Hs.L)]
      · rw [hi6, htk]
        omega
    case isFalse hge =>
      have hLo' : okm.length ≤ off.val := by scalar_tac
      have hcover : okm.length ≤ n * Hs.L := by omega
      have hoffLo : off.val = okm.length := by omega
      have hov : o.val.length ≤ off.val := by
        have : o.val.length = o.length := rfl
        omega
      rw [WP.spec_ok]
      refine ⟨hol', ?_⟩
      calc o.val.map w8 = (o.val.take off.val).map w8 := by rw [List.take_of_length_le hov]
        _ = (bL Hs (K.map w8) (Sl.map w8) c.val n).take off.val := hpre
        _ = _ := by
          rw [hoffLo]
          have hc := ceil_cover _ okm.length hL0
          rcases Nat.le_total n ((okm.length + Hs.L - 1) / Hs.L) with h | h
          · exact (take_bL Hs _ _ law.hHL c.val n _ okm.length h hcover).symm
          · exact take_bL Hs _ _ law.hHL c.val _ n okm.length h hc
  · exact ⟨0, rfl, by simp, rfl, by simp [Hide]⟩

open sha2_hmac in
/-- `derive` is steps 2 to 5 of PBKDF2 with `P = K` and `S = Sl`: the caller has done step 1. -/
theorem derive_spec (law : Lawful inst Hs Abs KS dv) (K Sl : List Std.U8)
    (prf salted : sha2_hmac.hmac.Hmac H D S) (hp : HAbs Hs Abs KS K [] prf)
    (hs : HAbs Hs Abs KS K Sl salted) (hS : Sl.length < 2 ^ 62) (c : Std.U32)
    (output : Slice Std.U8) (hLo : output.length ≤ (2 ^ 32 - 1) * Hs.L) :
    pbkdf2.derive inst prf salted c output ⦃ res => res.length = output.length ∧
      Pbkdf2.pbkdf2 Hs (Model.bytes (K.map w8)) (Model.bytes (Sl.map w8)) c.val output.length =
        some (Model.bytes (res.val.map w8)) ⦄ := by
  unfold pbkdf2.derive
  step with length_accepted_spec law as ⟨b, hb⟩
  have hb' : b = true := by rw [hb]; simp only [Slice.len_val, decide_eq_true_eq]; exact hLo
  step
  step with derive_loop_spec law K Sl prf salted hp hs hS c output hLo as ⟨res, h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [pbkdf2_eq Hs _ _ law.hLB law.hHL, h2, ite_f (by omega)]

open sha2_hmac in
/-- `pbkdf2` is `PBKDF2 (P, S, c, dkLen)` (RFC 8018 section 5.2) with HMAC over the hash as the
PRF: it refuses `c = 0`, and refuses a key the specification refuses, with `output` untouched. -/
theorem pbkdf2_spec (law : Lawful inst Hs Abs KS dv) (password salt : Slice Std.U8)
    (hS : salt.length < 2 ^ 62) (c : Std.U32) (output : Slice Std.U8) :
    pbkdf2.pbkdf2 inst password salt c output ⦃ r out =>
      (c.val = 0 ∧ r = .Err .NoIterations ∧ out = output) ∨
      (0 < c.val ∧ r = .Err .OutputTooLong ∧ out = output ∧
        Pbkdf2.pbkdf2 Hs (Model.bytes (password.val.map w8)) (Model.bytes (salt.val.map w8)) c.val
          output.length = none) ∨
      (0 < c.val ∧ r = .Ok () ∧ out.length = output.length ∧
        Pbkdf2.pbkdf2 Hs (Model.bytes (password.val.map w8)) (Model.bytes (salt.val.map w8)) c.val
          output.length = some (Model.bytes (out.val.map w8))) ⦄ := by
  unfold pbkdf2.pbkdf2
  split
  case isTrue h0 =>
    rw [WP.spec_ok]
    left
    exact ⟨by scalar_tac, rfl, rfl⟩
  case isFalse h0 =>
    have hc : 0 < c.val := by
      have : c ≠ 0#u32 := h0
      scalar_tac
    step with length_accepted_spec law as ⟨b, hb⟩
    split
    case isTrue hbt =>
      have hLo : output.length ≤ (2 ^ 32 - 1) * Hs.L := by
        rw [hbt] at hb; simp only [Slice.len_val] at hb; exact of_decide_eq_true hb.symm
      step with HmacP.new_unwiped_spec law password as ⟨prf, hp⟩
      step with clone_spec law password.val [] prf hp as ⟨salted, hs⟩
      step with update_unwiped_spec law password.val [] salted salt hs (by rw [List.length_nil]; omega) as ⟨salted1, hs1⟩
      step with derive_spec law password.val salt.val prf salted1 hp hs1 hS c output hLo
        as ⟨out, h1, h2⟩
      simp only [pbkdf2.wipe.wipe_frames, bind_ok, WP.spec_ok]
      exact Or.inr (Or.inr ⟨hc, rfl, h1, h2⟩)
    case isFalse hbf =>
      rw [WP.spec_ok]
      right; left
      have hLo : ¬ output.length ≤ (2 ^ 32 - 1) * Hs.L := by
        intro h; apply hbf; rw [hb]; simp only [Slice.len_val, decide_eq_true_eq]; exact h
      refine ⟨hc, rfl, rfl, ?_⟩
      rw [pbkdf2_eq Hs _ _ law.hLB law.hHL, ite_t (by omega)]

end Rust

end Pbkdf2.Pbkdf2P
