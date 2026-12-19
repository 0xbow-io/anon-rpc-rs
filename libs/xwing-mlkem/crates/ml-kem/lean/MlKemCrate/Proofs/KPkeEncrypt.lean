/-
K-PKE.Encrypt (FIPS 203 Algorithm 14) as `EncapsulationKey::encrypt` computes it. The key's `a_t`
holds Â's transpose and `t_hat` holds t̂, as `expand_spec` gives them; the ciphertext is written in
place through `sub_mut`, one compressed polynomial of `u` at a time, then `v`.
-/
import MlKemCrate.Proofs.KeyExpand
import MlKemCrate.Proofs.SpecForms

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate
open Sample

theorem setSlice_append {α : Type} (pre rest w : List α) (h : w.length ≤ rest.length) :
    (pre ++ rest).setSlice! pre.length w = pre ++ w ++ rest.drop w.length := by
  simp only [List.setSlice!, List.length_append, List.take_left', List.drop_append]
  have e : pre.length + rest.length - pre.length = rest.length := by omega
  rw [e, Nat.min_eq_left h]
  simp

@[step]
theorem sub_mut_spec {L : Std.Usize} (M : Std.Usize) (a : Std.Array Std.U8 L) (off : Std.Usize)
    (h : off.val + M.val ≤ L.val) :
    mlkem.sub_mut M a off ⦃ w back =>
      w.val = Encode.window a.val off.val M.val ∧
      ∀ w' : Std.Array Std.U8 M, (back w').val = a.val.setSlice! off.val w'.val ⦄ := by
  unfold mlkem.sub_mut
  step*
  have hlen : s.len = M := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val, s_post1, i_post]
    omega
  simp only [core.array.TryFromMutArraySlice.try_from, hlen, _root_.dite_true, bind_ok]
  show (ok (_, _)) ⦃ w back => _ ⦄
  simp only [WP.spec_ok]
  refine ⟨?_, fun w' => ?_⟩
  · simp [s_post, List.slice, Encode.window, i_post]
  · rw [s_post2]
    have hw : w'.val.length = s.val.length := by
      rw [w'.property]
      have := s_post1
      simp only [Slice.length] at this
      rw [this, i_post]; omega
    simp [Std.Array.length, hw]

/-- The bytes `compress_du` and `compress_dv` write: `w` of length `32 d` over `ct` from `off`, with
`specBytes w = ByteEncode_d(Compress_d(p))`. -/
def Written {L : Std.Usize} (d : Nat) (p : mlkem.poly.Poly) (ct ct' : Std.Array Std.U8 L)
    (off : Nat) : Prop :=
  ∃ w : List Std.U8, specBytes w = ByteEncode d ((polyOf p).map (Compress d)) ∧
    w.length = 32 * d ∧ ct'.val = ct.val.setSlice! off w

@[step]
theorem compress_du_spec (K : Std.Usize) {L : Std.Usize} (SECRET : Bool) (p : mlkem.poly.Poly)
    (hp : Bounded p 3329) (ct : Std.Array Std.U8 L) (off : Std.Usize)
    (h : off.val + 32 * du K ≤ L.val) :
    mlkem.compress_du K SECRET p ct off ⦃ ct' => Written (du K) p ct ct' off.val ⦄ := by
  unfold mlkem.compress_du
  split
  · have hK : K.val = 4 := (usize_eq_four K).1 (by assumption)
    have hd : du K = 11 := by simp [du, hK]
    rw [hd] at h ⊢
    step with sub_mut_spec 352#usize ct off (by simpa using h) as ⟨a, back, ha, hb⟩
    step with Encode.compress11_spec p hp a as ⟨a1, ha1⟩
    exact ⟨a1.val, ha1, by simp [a1.property], hb a1⟩
  · have hK : K.val ≠ 4 := fun e => by simp_all [usize_eq_four]
    have hd : du K = 10 := by simp [du, hK]
    rw [hd] at h ⊢
    split
    · step with sub_mut_spec 320#usize ct off (by simpa using h) as ⟨a, back, ha, hb⟩
      step with Encode.compress10_secret_spec p hp a as ⟨a1, ha1⟩
      exact ⟨a1.val, ha1, by simp [a1.property], hb a1⟩
    · step with sub_mut_spec 320#usize ct off (by simpa using h) as ⟨a, back, ha, hb⟩
      step with Encode.compress10_spec p hp a as ⟨a1, ha1⟩
      exact ⟨a1.val, ha1, by simp [a1.property], hb a1⟩

@[step]
theorem compress_dv_spec (K : Std.Usize) {L : Std.Usize} (SECRET : Bool) (p : mlkem.poly.Poly)
    (hp : Bounded p 3329) (ct : Std.Array Std.U8 L) (off : Std.Usize)
    (h : off.val + 32 * dv K ≤ L.val) :
    mlkem.compress_dv K SECRET p ct off ⦃ ct' => Written (dv K) p ct ct' off.val ⦄ := by
  unfold mlkem.compress_dv
  split
  · have hK : K.val = 4 := (usize_eq_four K).1 (by assumption)
    have hd : dv K = 5 := by simp [dv, hK]
    rw [hd] at h ⊢
    split
    · step with sub_mut_spec 160#usize ct off (by simpa using h) as ⟨a, back, ha, hb⟩
      step with Encode.compress5_secret_spec p hp a as ⟨a1, ha1⟩
      exact ⟨a1.val, ha1, by simp [a1.property], hb a1⟩
    · step with sub_mut_spec 160#usize ct off (by simpa using h) as ⟨a, back, ha, hb⟩
      step with Encode.compress5_spec p hp a as ⟨a1, ha1⟩
      exact ⟨a1.val, ha1, by simp [a1.property], hb a1⟩
  · have hK : K.val ≠ 4 := fun e => by simp_all [usize_eq_four]
    have hd : dv K = 4 := by simp [dv, hK]
    rw [hd] at h ⊢
    split
    · step with sub_mut_spec 128#usize ct off (by simpa using h) as ⟨a, back, ha, hb⟩
      step with Encode.compress4_secret_spec p hp a as ⟨a1, ha1⟩
      exact ⟨a1.val, ha1, by simp [a1.property], hb a1⟩
    · step with sub_mut_spec 128#usize ct off (by simpa using h) as ⟨a, back, ha, hb⟩
      step with Encode.compress4_spec p hp a as ⟨a1, ha1⟩
      exact ⟨a1.val, ha1, by simp [a1.property], hb a1⟩

theorem arr_set_get! {α : Type} [Inhabited α] {N : Std.Usize} (u : Std.Array α N) (g : Std.Usize)
    (x : α) (j : Nat) (hj : j < N.val) :
    (u.set g x).val[j]! = if j = g.val then x else u.val[j]! := by
  have hl : u.val.length = N.val := u.property
  simp only [Std.Array.set_val_eq]
  rw [getElem!_pos _ _ (by simp [hl, hj]), getElem!_pos _ _ (by simp [hl, hj]),
    List.getElem_set]
  by_cases h : j = g.val
  · subst h; simp
  · simp [h, Ne.symm h]

theorem arr_len {α : Type} {N : Std.Usize} (u : Std.Array α N) : u.val.length = N.val := u.property

theorem arr_get_eq {α : Type} [Inhabited α] {N : Std.Usize} (u : Std.Array α N) (j : Nat)
    (h : j < N.val) : u.val[j]'(by rw [arr_len]; exact h) = u.val[j]! :=
  (getElem!_pos _ _ _).symm

theorem set_get_self! {α : Type} [Inhabited α] {N : Std.Usize} (u : Std.Array α N) (g : Std.Usize)
    (x : α) (h : g.val < N.val) : (u.set g x).val[g.val]! = x := by
  rw [arr_set_get! _ _ _ _ h]; simp

theorem set_get_ne! {α : Type} [Inhabited α] {N : Std.Usize} (u : Std.Array α N) (g : Std.Usize)
    (x : α) (j : Nat) (hj : j < N.val) (hne : j ≠ g.val) : (u.set g x).val[j]! = u.val[j]! := by
  rw [arr_set_get! _ _ _ _ hj, ite_neg' hne]

theorem set0_get0 {α : Type} [Inhabited α] {N : Std.Usize} (u : Std.Array α N) (x : α)
    (h : 0 < N.val) : (u.set 0#usize x).val[0]! = x :=
  set_get_self! u 0#usize x h

theorem set0_get1 {α : Type} [Inhabited α] (u : Std.Array α 2#usize) (x : α) :
    (u.set 0#usize x).val[1]! = u.val[1]! :=
  set_get_ne! u 0#usize x 1 (by simp) (by simp)

theorem set1_get0 {α : Type} [Inhabited α] (u : Std.Array α 2#usize) (x : α) :
    (u.set 1#usize x).val[0]! = u.val[0]! :=
  set_get_ne! u 1#usize x 0 (by simp) (by simp)

theorem set1_get1 {α : Type} [Inhabited α] (u : Std.Array α 2#usize) (x : α) :
    (u.set 1#usize x).val[1]! = x :=
  set_get_self! u 1#usize x (by simp)

/-- The NTT of the noise row `0` in place, each reduced: `encrypt`'s and `from_seed`'s first
loops. -/
def NttRow {K : Std.Usize} (noise0 noise : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize)
    (r : Nat) (n : Nat) : Prop :=
  (∀ t < n, polyOf ((noise.val[r]!).val[t]!) = NTT (polyOf ((noise0.val[r]!).val[t]!)) ∧
    Bounded ((noise.val[r]!).val[t]!) 1665) ∧
  (∀ t, n ≤ t → t < K.val → (noise.val[r]!).val[t]! = (noise0.val[r]!).val[t]!) ∧
  noise.val[1 - r]! = noise0.val[1 - r]!

theorem encrypt_loop0_spec {K : Std.Usize} (noise0 noise : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize)
    (i : Std.Usize) (hi : i.val ≤ K.val)
    (hb : ∀ t < K.val, Bounded ((noise0.val[0]!).val[t]!) 3329)
    (hinv : NttRow noise0 noise 0 i.val) :
    mlkem.EncapsulationKey.encrypt_loop0 noise i ⦃ r => NttRow noise0 r 0 K.val ⦄ := by
  unfold mlkem.EncapsulationKey.encrypt_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize × Std.Usize) => K.val - x.2.val)
    (fun x => x.2.val ≤ K.val ∧ NttRow noise0 x.1 0 x.2.val)
  · rintro ⟨noise, i⟩ ⟨hi, h1, h2, h3⟩
    simp only at hi h1 h2 h3 ⊢
    unfold mlkem.EncapsulationKey.encrypt_loop0.body
    split
    · rename_i hlt
      have hlt' : i.val < K.val := hlt
      have hl0 : 0 < (2#usize).val := by simp
      step as ⟨a, back, ha, hback⟩
      step as ⟨p, back1, hp, hback1⟩
      have hp' : p = (noise0.val[0]!).val[i.val]! := by
        rw [hp, arr_get_eq _ _ hlt', ha, arr_get_eq _ _ hl0]
        exact h2 i.val (le_refl _) hlt'
      step with ntt_spec p (by rw [hp']; exact hb _ hlt') as ⟨p1, hn1, hn2⟩
      step as ⟨a2, back2, ha2, hback2⟩
      step as ⟨p2, back3, hp2, hback3⟩
      have hp2' : p2 = p1 := by
        rw [hp2, arr_get_eq _ _ hlt', ha2, arr_get_eq _ _ hl0, hback, set0_get0 _ _ hl0,
          hback1, set_get_self! _ _ _ hlt']
      step with reduce_spec p2 as ⟨p3, hr1, hr2⟩
      step as ⟨i1, hi1⟩
      have ea2 : a2 = a.set i p1 := by
        rw [ha2, arr_get_eq _ _ hl0, hback, set0_get0 _ _ hl0, hback1]
      have hsq : ∀ t < K.val, ((back2 (back3 p3)).val[0]!).val[t]! =
          if t = i.val then p3 else (noise.val[0]!).val[t]! := by
        intro t ht
        rw [hback2, set0_get0 _ _ hl0, hback3, ea2, arr_set_get! _ _ _ _ ht,
          arr_set_get! _ _ _ _ ht, ha, arr_get_eq _ _ hl0]
        by_cases e : t = i.val <;> simp only [e, ↓reduceIte]
      refine ⟨by omega, ⟨fun t ht => ?_, fun t ht1 ht2 => ?_, ?_⟩, by omega⟩
      · rw [hsq t (by omega)]
        by_cases e : t = i.val
        · rw [ite_pos' e, hr1, hp2', hn1, hp', e]
          exact ⟨rfl, fun j hj => by have := hr2 j hj; omega⟩
        · rw [ite_neg' e]; exact h1 t (by omega)
      · rw [hsq t ht2, ite_neg' (by omega)]; exact h2 t (by omega) ht2
      · simp only [Nat.sub_zero] at h3 ⊢
        rw [hback2, set0_get1, hback, set0_get1]
        exact h3
    · rename_i hnot
      have : ¬ i.val < K.val := hnot
      simp only [WP.spec_ok]
      have hiK : i.val = K.val := by omega
      rw [hiK] at h1 h2
      exact ⟨h1, h2, h3⟩
  · exact ⟨hi, hinv⟩

theorem inRange_bounded (p : mlkem.poly.Poly) (h : InRange p) : Bounded p 4096 :=
  fun k hk => by have := h k hk; omega

/-- Polynomial `t` of `u` as `encrypt` computes it: NTT⁻¹ of row `t` of `a_t` times ŷ, plus
`e₁[t]`. -/
def uRust {K EK CT : Std.Usize} (self : mlkem.EncapsulationKey K EK CT)
    (noise : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize) (t : Nat) : Poly :=
  polyAdd (NTTInv (dot K.val (vecOf (self.a_t.val[t]!)) (vecOf (noise.val[0]!))))
    (polyOf ((noise.val[1]!).val[t]!))

/-- The first `n` bytes of `ct` are the encodings of `enc 0, …, enc (i - 1)`, `d` bytes each, and
the rest are `ct0`'s. -/
def Prefix {L : Std.Usize} (enc : Nat → Bytes) (d : Nat) (ct0 ct : Std.Array Std.U8 L)
    (i : Nat) : Prop :=
  ∃ pre : List Std.U8, ct.val = pre ++ ct0.val.drop (i * d) ∧ pre.length = i * d ∧
    specBytes pre = (List.range i).flatMap enc

theorem prefix_step {L : Std.Usize} (enc : Nat → Bytes) (d : Nat) (ct0 ct ct' : Std.Array Std.U8 L)
    (i : Nat) (hd : (i + 1) * d ≤ L.val) (h : Prefix enc d ct0 ct i) (w : List Std.U8)
    (hw : specBytes w = enc i) (hwl : w.length = d) (hct : ct'.val = ct.val.setSlice! (i * d) w) :
    Prefix enc d ct0 ct' (i + 1) := by
  obtain ⟨pre, h1, h2, h3⟩ := h
  have hl0 : ct0.val.length = L.val := ct0.property
  refine ⟨pre ++ w, ?_, by rw [List.length_append, h2, hwl, Nat.succ_mul], ?_⟩
  · rw [hct, h1, ← h2, setSlice_append _ _ _ (by rw [List.length_drop, hwl, h2]; rw [Nat.succ_mul] at hd; omega),
      List.drop_drop, hwl, h2, ← Nat.succ_mul]
  · rw [specBytes_append, h3, hw, List.range_succ, List.flatMap_append]
    simp

theorem encrypt_loop1_spec {K EK CT : Std.Usize} (hP : Params K EK CT) (SECRET : Bool)
    (self : mlkem.EncapsulationKey K EK CT) (hE : EkOk self)
    (noise : Std.Array (Std.Array mlkem.poly.Poly K) 2#usize)
    (hn0 : ∀ t < K.val, Bounded ((noise.val[0]!).val[t]!) 1665)
    (hn1 : ∀ t < K.val, Bounded ((noise.val[1]!).val[t]!) 3)
    (ct0 ct : Std.Array Std.U8 CT) (acc : mlkem.poly.Poly) (i : Std.Usize) (hi : i.val ≤ K.val)
    (hinv : Prefix (fun t => ByteEncode (du K) ((uRust self noise t).map (Compress (du K))))
      (32 * du K) ct0 ct i.val) :
    mlkem.EncapsulationKey.encrypt_loop1 SECRET self ct noise acc i ⦃ r =>
      r.1 = self ∧ Prefix (fun t => ByteEncode (du K) ((uRust self noise t).map (Compress (du K))))
        (32 * du K) ct0 r.2.1 K.val ⦄ := by
  have hK := hP.k
  have hC := hP.ct
  have hdu := du_le K
  unfold mlkem.EncapsulationKey.encrypt_loop1
  apply loop.spec_decr_nat
    (fun (x : Std.Array Std.U8 CT × mlkem.poly.Poly × Std.Usize) => K.val - x.2.2.val)
    (fun x => x.2.2.val ≤ K.val ∧
      Prefix (fun t => ByteEncode (du K) ((uRust self noise t).map (Compress (du K))))
        (32 * du K) ct0 x.1 x.2.2.val)
  · rintro ⟨ct, acc, i⟩ ⟨hi, ho⟩
    simp only at hi ho ⊢
    unfold mlkem.EncapsulationKey.encrypt_loop1.body
    split
    · rename_i hlt
      have hlt' : i.val < K.val := hlt
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      have ea : a = self.a_t.val[i.val]! := by rw [ha, arr_get_eq _ _ hlt']
      have ea1 : a1 = noise.val[0]! := by rw [ha1, arr_get_eq _ _ (by simp)]
      have hab : ∀ t < K.val, Bounded (a.val[t]!) 4096 := by
        intro t ht
        have := (hE.2.1 (i.val * K.val + t) (by nlinarith)).2
        rw [matAt, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt ht] at this
        rw [ea]; exact inRange_bounded _ this
      step with basemul_acc_spec acc a a1 hK.2 hab (by rw [ea1]; exact hn0) as ⟨b, hb1, hb2⟩
      step with invntt_tomont_spec b hb1 as ⟨c, hc1, hc2⟩
      step as ⟨a2, ha2⟩
      step as ⟨p, hp⟩
      have ep : p = (noise.val[1]!).val[i.val]! := by
        rw [hp, arr_get_eq _ _ hlt', ha2, arr_get_eq _ _ (by simp)]
      step with add_assign_spec c p 3329 3 hc2 (by rw [ep]; exact hn1 _ hlt') (by norm_num)
        as ⟨d, hd1, hd2⟩
      step with reduce_spec d as ⟨e, he1, he2⟩
      step with poly_bytes_du_spec K as ⟨n, hn⟩
      have hmul : i.val * n.val ≤ 4 * 352 := Nat.mul_le_mul (by omega) (by rw [hn]; omega)
      step as ⟨o, ho1⟩
      have hle : (i.val + 1) * (32 * du K) ≤ CT.val := by
        rw [hC]; have := Nat.mul_le_mul_right (32 * du K) (show i.val + 1 ≤ K.val by omega)
        nlinarith
      have eo : o.val = i.val * (32 * du K) := by rw [ho1, hn]
      step with compress_du_spec K SECRET e (fun t ht => by have := he2 t ht; omega) ct o
        (by rw [eo]; rw [Nat.succ_mul] at hle; omega) as ⟨ct1, hw⟩
      obtain ⟨w, hw1, hw2, hw3⟩ := hw
      step as ⟨i3, hi3⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi3]
      refine prefix_step _ _ ct0 ct ct1 i.val hle ho w ?_ hw2 (by rw [hw3, eo])
      rw [hw1, he1, hd1, hc1, hb2, invntt_cancel, ep, ea, ea1]
      rfl
    · rename_i hnot
      have : ¬ i.val < K.val := hnot
      simp only [WP.spec_ok]
      have hiK : i.val = K.val := by omega
      rw [hiK] at ho
      exact ⟨trivial, ho⟩
  · exact ⟨hi, hinv⟩

theorem poly_wipe_ok (p : mlkem.poly.Poly) : ∃ y, mlkem.poly.Poly.Insts.Ct_wipeWipeWipe.wipe p = ok y := by
  unfold mlkem.poly.Poly.Insts.Ct_wipeWipeWipe.wipe
  obtain ⟨b, hb⟩ := wipe_array (ct_wipe.wipe.Wipe.Blanket I16.Insts.Ct_wipeWipePlain)
    (fun _ => ⟨_, rfl⟩) p
  exact ⟨b, by rw [hb]; simp⟩

@[step]
theorem poly_wipe_spec (p : mlkem.poly.Poly) :
    mlkem.poly.Poly.Insts.Ct_wipeWipeWipe.wipe p ⦃ _ => True ⦄ := by
  obtain ⟨y, hy⟩ := poly_wipe_ok p
  rw [hy]; simp

@[step]
theorem polys_wipe_spec {K : Std.Usize} (a : Std.Array mlkem.poly.Poly K) :
    Array.Insts.Ct_wipeWipeWipe.wipe mlkem.poly.Poly.Insts.Ct_wipeWipeWipe a ⦃ _ => True ⦄ :=
  Encode.enc_wipe_ok _ poly_wipe_ok a

@[step]
theorem noise_wipe_spec {K N : Std.Usize} (a : Std.Array (Std.Array mlkem.poly.Poly K) N) :
    Array.Insts.Ct_wipeWipeWipe.wipe
      (Array.Insts.Ct_wipeWipeWipe K mlkem.poly.Poly.Insts.Ct_wipeWipeWipe) a ⦃ _ => True ⦄ := by
  apply Encode.enc_wipe_ok
  intro x
  obtain ⟨b, hb, _⟩ := ok_of_spec (polys_wipe_spec x)
  exact ⟨b, hb⟩

theorem rowOf_get! (k : Nat) (f : Nat → Poly) (t : Nat) (ht : t < k) : (rowOf k f)[t]! = f t := by
  unfold rowOf
  rw [getElem!_pos _ _ (by simp [ht])]
  simp

theorem rowOf_map_get! (k : Nat) (f : Nat → Poly) (g : Poly → Poly) (t : Nat) (ht : t < k) :
    ((rowOf k f).map g)[t]! = g (f t) := by
  unfold rowOf
  rw [getElem!_pos _ _ (by simp [ht])]
  simp

theorem matOf_get! (k : Nat) (M : Nat → Nat → Poly) (i j : Nat) (hi : i < k) (hj : j < k) :
    ((matOf k M)[i]!)[j]! = M i j := by
  unfold matOf
  rw [getElem!_pos _ i (by simp [hi])]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
  exact rowOf_get! k (M i) j hj

theorem byteDecode12Vec_get! (k : Nat) (B : Bytes) (j : Nat) (hj : j < k) :
    (ByteDecode12Vec k B)[j]! = ByteDecode12 (slice B (384 * j) (384 * j + 384)) := by
  unfold ByteDecode12Vec
  rw [getElem!_pos _ _ (by simp [hj])]
  simp [Nat.mul_succ]

theorem polyFoldl_congr (k : Nat) (f g : Nat → Poly) (h : ∀ j < k, f j = g j) (init : Poly) :
    (List.range k).foldl (fun acc j => polyAdd acc (f j)) init =
      (List.range k).foldl (fun acc j => polyAdd acc (g j)) init :=
  List.foldl_ext _ _ _ fun a b hb => by rw [h b (List.mem_range.1 hb)]

theorem matTMulVec_get! (k : Nat) (A : PolyMat) (y : PolyVec) (t : Nat) (ht : t < k) :
    (matTMulVec k A y)[t]! =
      (List.range k).foldl (fun acc j => polyAdd acc (MultiplyNTTs (A[j]!)[t]! y[j]!)) polyZero := by
  unfold matTMulVec
  rw [getElem!_pos _ _ (by simp [ht])]
  simp

theorem toList_eq_range_map (u : PolyVec) (k : Nat) (F : Nat → Poly) (hs : u.size = k)
    (h : ∀ t < k, u[t]! = F t) : u.toList = (List.range k).map F := by
  apply List.ext_getElem (by simp [hs])
  intro n h1 h2
  simp only [List.length_map, List.length_range] at h2
  rw [List.getElem_map, List.getElem_range]
  have := h n h2
  rw [getElem!_pos u n (by omega)] at this
  simpa using this

theorem vecAdd_size (k : Nat) (X : PolyVec) (f : Nat → Poly) (hX : X.size = k) :
    (vecAdd X (rowOf k f)).size = k := by
  simp [vecAdd, rowOf, hX]

theorem vecAdd_get! (k : Nat) (X : PolyVec) (f : Nat → Poly) (hX : X.size = k) (t : Nat)
    (ht : t < k) : (vecAdd X (rowOf k f))[t]! = polyAdd X[t]! (f t) := by
  unfold vecAdd
  rw [getElem!_pos _ _ (by simp [rowOf, hX, ht]), getElem!_pos X t (by omega)]
  simp [rowOf]

theorem vec_map_get! (X : PolyVec) (f : Poly → Poly) (t : Nat) (ht : t < X.size) :
    (X.map f)[t]! = f X[t]! := by
  rw [getElem!_pos _ _ (by simp [ht]), getElem!_pos X t ht]
  simp

theorem matTMulVec_size (k : Nat) (A : PolyMat) (y : PolyVec) : (matTMulVec k A y).size = k := by
  simp [matTMulVec]

theorem div_mod_entry (K t j : Nat) (hj : j < K) : (t * K + j) / K = t ∧ (t * K + j) % K = j := by
  have hK : 0 < K := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem bounded_of_cbd (p : mlkem.poly.Poly) (b : Int) (hb : 3 ≤ b)
    (h : ∀ i < 256, -2 ≤ (p.val[i]!).val ∧ (p.val[i]!).val ≤ 2) : Bounded p b :=
  fun i hi => by have := h i hi; omega

/-- K-PKE.Encrypt (FIPS 203 Algorithm 14) for the parameter set `P` of rank `K`, with the key that
`expand_spec` gives. -/
theorem encrypt_spec {K EK CT : Std.Usize} (hP : Params K EK CT) (SECRET : Bool)
    (self : mlkem.EncapsulationKey K EK CT) (hE : EkOk self) (msg coins : Std.Array Std.U8 32#usize)
    (ct : Std.Array Std.U8 CT) (P : ParamSet) (hPk : P.k = K.val) (hPdu : P.du = du K)
    (hPdv : P.dv = dv K) (hη₁ : P.η₁ = 2) (hη₂ : P.η₂ = 2) :
    mlkem.EncapsulationKey.encrypt SECRET self msg coins ct ⦃ ct' =>
      some (specBytes ct'.val) = KPKE.Encrypt P (specBytes self.bytes.val) (specBytes msg.val)
        (specBytes coins.val) ⦄ := by
  have hK4 := hP.k
  have hC := hP.ct
  have hdu := du_le K
  have hdv : dv K ≤ 5 := by unfold dv; split <;> omega
  have hpos : 0 < K.val := hK4.1
  unfold mlkem.EncapsulationKey.encrypt
  step with noise_vectors_spec coins _ hK4.2 as ⟨noise1, hn1⟩
  step as ⟨i, hi⟩
  step with nonce_byte_spec i (by omega) as ⟨i1, hi1⟩
  step with prf_cbd2_spec coins i1 _ as ⟨e2, he2a, he2b⟩
  have hrow0 : ∀ t < K.val, noiseAt noise1 t = (noise1.val[0]!).val[t]! := by
    intro t ht; unfold noiseAt; rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
  have hrow1 : ∀ t < K.val, noiseAt noise1 (K.val + t) = (noise1.val[1]!).val[t]! := by
    intro t ht
    have := div_mod_entry K.val 1 t ht
    rw [Nat.one_mul] at this
    unfold noiseAt; rw [this.1, this.2]
  step with encrypt_loop0_spec noise1 noise1 0#usize (by simp)
    (fun t ht => by rw [← hrow0 t ht]; exact bounded_of_cbd _ _ (by norm_num) (hn1 t (by omega)).2)
    ⟨fun t ht => absurd ht (by simp), fun _ _ _ => rfl, rfl⟩ as ⟨noise2, hN⟩
  obtain ⟨hN1, -, hN3⟩ := hN
  simp only [Nat.sub_zero] at hN3
  have hN1' : ∀ t < K.val, Bounded ((noise2.val[1]!).val[t]!) 3 := by
    intro t ht
    rw [hN3, ← hrow1 t ht]
    exact bounded_of_cbd _ _ (le_refl _) (hn1 (K.val + t) (by omega)).2
  step with encrypt_loop1_spec hP SECRET self hE noise2 (fun t ht => (hN1 t ht).2) hN1' ct ct _
    0#usize (by simp) ⟨[], by simp, by simp, by simp [specBytes]⟩ as ⟨self1, ct1, acc, hs1, hpre⟩
  subst self1
  have hl0 : 0 < (2#usize).val := by simp
  step as ⟨a1, ha1⟩
  have ea1 : a1 = noise2.val[0]! := by rw [ha1, arr_get_eq _ _ hl0]
  have hy : ∀ j < K.val, polyOf (a1.val[j]!) = NTT (SamplePolyCBD 2 (PRF 2 (specBytes coins.val) (byte j))) := by
    intro j hj
    rw [ea1, (hN1 j hj).1, ← hrow0 j hj, (hn1 j (by omega)).1]
  have htb : ∀ t < K.val, Bounded (self.t_hat.val[t]!) 4096 :=
    fun t ht k hk => by have := (hE.1 t ht).2 k hk; omega
  step with basemul_acc_spec acc self.t_hat a1 hK4.2 htb (fun t ht => by rw [ea1]; exact (hN1 t ht).2)
    as ⟨acc1, hb1, hb2⟩
  step with invntt_tomont_spec acc1 hb1 as ⟨acc2, hc1, hc2⟩
  step with add_assign_spec acc2 e2 3329 3 hc2 (bounded_of_cbd _ _ (le_refl _) he2b) (by norm_num)
    as ⟨acc3, hd1, hd2⟩
  step with Encode.decompress1_spec msg as ⟨mu, hm1, hm2⟩
  step with add_assign_spec acc3 mu (3329 + 3 - 1) 3329 hd2
    (fun k hk => by have := hm2 k hk; omega) (by norm_num) as ⟨acc4, hf1, hf2⟩
  step with reduce_spec acc4 as ⟨acc5, hg1, hg2⟩
  step with poly_bytes_du_spec K as ⟨n, hn⟩
  have hmul : K.val * n.val ≤ 4 * 352 := Nat.mul_le_mul hK4.2 (by rw [hn]; omega)
  step as ⟨o, ho⟩
  have eo : o.val = K.val * (32 * du K) := by rw [ho, hn]
  step with compress_dv_spec K SECRET acc5 (fun k hk => by have := hg2 k hk; omega) ct1 o
    (by rw [eo, hC]; ring_nf; omega) as ⟨ct2, hw⟩
  step*
  obtain ⟨w, hw1, hw2, hw3⟩ := hw
  obtain ⟨pre, hp1, hp2, hp3⟩ := hpre
  have hl : (ct.val.drop (K.val * (32 * du K))).length = 32 * dv K := by
    rw [List.length_drop, arr_len, hC]; ring_nf; omega
  have hct2 : ct2.val = pre ++ w := by
    rw [hw3, hp1, eo, ← hp2, setSlice_append _ _ _ (by rw [hp2, hl, hw2]), hp2, List.drop_drop,
      List.drop_eq_nil_of_le (by rw [arr_len, hC, hw2]; ring_nf; omega)]
    simp
  set ek := specBytes self.bytes.val with hek
  set r := specBytes coins.val with hr
  let M : Nat → Nat → Poly := fun i j => polyOf (matAt self.a_t (j * K.val + i))
  have hM : ∀ i < P.k, ∀ j < P.k,
      SampleNTT XOF (slice ek (384 * P.k) (384 * P.k + 32) ++ [byte j, byte i]) = some (M i j) := by
    intro i hi j hj
    rw [hPk] at hi hj ⊢
    have e := hE.2.1 (j * K.val + i) (by nlinarith)
    have hdm := div_mod_entry K.val j i hi
    have e1 := e.1
    rw [hdm.1, hdm.2] at e1
    exact e1
  rw [kpkeEncrypt_eq P ek _ r M hM, hct2, specBytes_append, hp3, hw1]
  simp only [hPk, hPdu, hPdv, hη₁, hη₂, Option.some.injEq]
  have hu : (vecAdd ((matTMulVec K.val (matOf K.val M)
      ((rowOf K.val fun t => SamplePolyCBD 2 (PRF 2 r (byte t))).map NTT)).map NTTInv)
      (rowOf K.val fun t => SamplePolyCBD 2 (PRF 2 r (byte (K.val + t))))).toList =
      (List.range K.val).map (uRust self noise2) := by
    have hX : (((matTMulVec K.val (matOf K.val M)
        ((rowOf K.val fun t => SamplePolyCBD 2 (PRF 2 r (byte t))).map NTT)).map NTTInv)).size =
        K.val := by simp [matTMulVec_size]
    apply toList_eq_range_map _ _ _ (vecAdd_size _ _ _ hX)
    intro t ht
    rw [vecAdd_get! _ _ _ hX t ht, vec_map_get! _ _ _ (by rw [matTMulVec_size]; exact ht),
      matTMulVec_get! _ _ _ t ht]
    unfold uRust dot
    refine congrArg₂ polyAdd (congrArg NTTInv ?_) ?_
    · apply polyFoldl_congr
      intro j hj
      rw [matOf_get! _ _ _ _ hj ht, rowOf_map_get! _ _ _ _ hj, vecOf_getElem! _ _ hj,
        vecOf_getElem! _ _ hj, ← ea1, hy j hj]
      have hdm := div_mod_entry K.val t j hj
      simp only [M, matAt, hdm.1, hdm.2]
    · rw [hN3, ← hrow1 t ht, (hn1 (K.val + t) (by omega)).1]
  rw [hu, List.flatMap_map, hPdu, hPdv]
  apply congrArg (List.flatMap _ (List.range K.val) ++ ·)
  refine congrArg (fun v => ByteEncode (dv K) (Vector.map (Compress (dv K)) v)) ?_
  have hdot : dot K.val (vecOf self.t_hat) (vecOf a1) = dot K.val
      (ByteDecode12Vec K.val (slice ek 0 (384 * K.val)))
      (Array.map NTT (rowOf K.val fun t => SamplePolyCBD 2 (PRF 2 r (byte t)))) := by
    apply dot_congr
    · intro j hj
      rw [vecOf_getElem! _ _ hj, (hE.1 j hj).1, byteDecode12Vec_get! _ _ _ hj,
        slice_slice _ _ _ _ (by omega) (by omega)]
    · intro j hj
      rw [vecOf_getElem! _ _ hj, hy j hj, rowOf_map_get! _ _ _ _ hj]
  rw [hg1, hf1, hd1, hc1, hb2, invntt_cancel, hm1, he2a, specByte_eq_byte i1 (K.val + K.val)
    (by rw [hi1, hi]; omega), hdot]
