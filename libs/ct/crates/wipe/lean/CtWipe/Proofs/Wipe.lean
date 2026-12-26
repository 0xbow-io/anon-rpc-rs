/-
What each `Wipe` implementation leaves: `Wipes W f w` says that `W.wipe` leaves `f x` in place of
`x`, and that `W.wipe_all` and `W.wipe_short` leave the same in every item of a slice.
-/
import CtWipe.Proofs.Fill

open Aeneas Aeneas.Std Result

namespace ct_wipe

/-- `W`, an implementation of `Wipe`, leaves `f x` in place of `x`, one value or a slice at a time.
A slice of arrays wipes as the slice of their items, whose count must fit a `usize`: `w` is how
many items one value spreads into. -/
structure Wipes {T : Type _} (W : wipe.Wipe T) (f : T → T) (w : Nat) : Prop where
  wipe : ∀ x, W.wipe x ⦃ r => r = f x ⦄
  wipe_all : ∀ s : Slice T, s.length * w ≤ Usize.max → W.wipe_all s ⦃ r => r.val = s.val.map f ⦄
  wipe_short : ∀ s : Slice T, s.length * w ≤ Usize.max → W.wipe_short s ⦃ r => r.val = s.val.map f ⦄

/-- A computation that returns `v` is `ok v`. -/
theorem eq_ok_of_spec {T : Type _} {m : Result T} {v : T} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  cases m with
  | ret x => rw [(WP.spec_ok x).mp h]
  | vis e k => simp at h
  | div => simp at h

/-- A `Plain` type's wipe leaves its default value. `hd` and `hc` are what `Copy` and `Default`
promise: `default` returns and `clone` copies. -/
theorem plain_wipes {T : Type _} (P : wipe.Plain T) (d : T)
    (hd : P.coredefaultDefaultInst.default = ok d)
    (hc : P.coremarkerCopyInst.cloneInst.clone d = ok d) :
    Wipes (wipe.Wipe.Blanket P) (fun _ => d) 1 where
  wipe x := by
    show wipe.Wipe.Blanket.wipe P x ⦃ _ ⦄
    unfold wipe.Wipe.Blanket.wipe core.slice.raw.from_mut
    simp only [hd, bind_ok]
    apply WP.spec_bind (fill_volatile_spec _ _ d)
    intro r hr
    simp only [Slice.from_val, List.length_singleton, List.replicate_one] at hr
    simp [WP.spec_ok, hr]
  wipe_all s _ := by
    show wipe.Wipe.Blanket.wipe_all P s ⦃ _ ⦄
    unfold wipe.Wipe.Blanket.wipe_all
    simp only [hd, bind_ok, List.map_const']
    exact fill_spec _ s d hc
  wipe_short s _ := by
    show wipe.Wipe.Blanket.wipe_short P s ⦃ _ ⦄
    unfold wipe.Wipe.Blanket.wipe_short
    simp only [hd, bind_ok, List.map_const']
    exact fill_volatile_spec _ s d

/-- An octet's wipe leaves zero. -/
theorem u8_wipes : Wipes (wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) (fun _ => 0#u8) 1 :=
  plain_wipes _ _ rfl rfl

open _root_.Aeneas.Std.core.slice in
/-- The default's loop replaces every item `x` with `W.wipe x`. -/
theorem default_loop {T : Type _} (W : wipe.Wipe T) (f : T → T)
    (h : ∀ x, W.wipe x ⦃ r => r = f x ⦄) (s : Slice T) :
    wipe.Wipe.wipe_all.default_loop W { slice := s, i := 0 } (fun im => im) ⦃ r =>
      r.slice.val = s.val.map f ⦄ := by
  unfold wipe.Wipe.wipe_all.default_loop
  rcases isEmpty_or_nonempty T with he | hn
  · have hs : s.val = [] := List.eq_nil_of_length_eq_zero (by
      by_contra h0
      exact he.false (s.val[0]'(by omega)))
    apply loop.spec_decr_nat (fun _ => 0) (fun p => p.1.slice = s ∧ p.2 = fun im => im)
    · rintro ⟨it, back⟩ ⟨hit, hback⟩
      simp only at hit hback
      subst hback
      unfold wipe.Wipe.wipe_all.default_loop.body iter.IteratorIterMut.next
      simp [WP.spec_ok, hit, hs]
    · exact ⟨rfl, rfl⟩
  · obtain ⟨x0⟩ := hn
    let _ : Inhabited T := ⟨x0⟩
    apply WP.spec_mono (iter.IterMut.loop_updateBody.spec W.wipe (fun _ x y => y = f x)
      (wipe.Wipe.wipe_all.default_loop.body W) { slice := s, i := 0 } rfl (fun _ _ => h _))
    rintro r ⟨hl, hr⟩
    simp only at hl hr
    apply List.ext_getElem
    · simpa using hl
    · intro k h1 h2
      have h3 := hr k (by simpa using h2)
      rw [getElem!_pos r.slice.val k h1, getElem!_pos s.val k (by simpa using h2)] at h3
      rw [h3, List.getElem_map]

/-- The trait's default `wipe_all` wipes every item. -/
theorem default_wipe_all {T : Type _} (W : wipe.Wipe T) (f : T → T)
    (h : ∀ x, W.wipe x ⦃ r => r = f x ⦄) (s : Slice T) :
    wipe.Wipe.wipe_all.default W s ⦃ r => r.val = s.val.map f ⦄ := by
  unfold wipe.Wipe.wipe_all.default
    MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    _root_.Aeneas.Std.core.slice.Slice.iter_mut
  simp only [bind_ok]
  apply WP.spec_bind (default_loop W f h s)
  intro r hr
  exact (WP.spec_ok _).mpr hr

/-- An implementation that takes the trait's defaults wipes every item as `wipe` does. -/
theorem default_wipes {T : Type _} (W : wipe.Wipe T) (f : T → T)
    (ha : W.wipe_all = wipe.Wipe.wipe_all.default W)
    (hs : W.wipe_short = wipe.Wipe.wipe_short.default W)
    (h : ∀ x, W.wipe x ⦃ r => r = f x ⦄) : Wipes W f 1 where
  wipe := h
  wipe_all s _ := ha ▸ default_wipe_all W f h s
  wipe_short s _ := by
    rw [hs]
    unfold wipe.Wipe.wipe_short.default
    rw [ha]
    exact default_wipe_all W f h s

/-- The wipe of a slice wipes every item. -/
theorem slice_wipe {T : Type _} (W : wipe.Wipe T) (f : T → T) (w : Nat) (h : Wipes W f w)
    (s : Slice T) (hw : s.length * w ≤ Usize.max) :
    Slice.Insts.Ct_wipeWipeWipe.wipe W s ⦃ r => r.val = s.val.map f ⦄ :=
  h.wipe_all s hw

/-- `f` on every item of an array. -/
def mapItems {T : Type _} {N : Std.Usize} (f : T → T) (a : Array T N) : Array T N :=
  Array.from (a.val.map f) (by rw [List.length_map]; exact a.property)

/-- The wipe of an array wipes every item, at any length. -/
theorem array_wipe {T : Type _} {N : Std.Usize} (W : wipe.Wipe T) (f : T → T) (w : Nat)
    (h : Wipes W f w) (hw : N.val * w ≤ Usize.max) (a : Array T N) :
    Array.Insts.Ct_wipeWipeWipe.wipe W a ⦃ r => r = mapItems f a ⦄ := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe core.mem.size_of
  simp only [bind_ok, lift, Array.to_slice_mut]
  have hl : (Array.to_slice a).length * w ≤ Usize.max := by simpa using hw
  have key : ∀ s1 : Slice T, s1.val = (Array.to_slice a).val.map f →
      Array.from_slice a s1 = mapItems f a := by
    intro s1 hs1
    have hv : (Array.to_slice a).val = a.val := Array.val_to_slice a
    apply Std.Array.ext
    rw [Array.from_slice_val]
    · rw [hs1, hv]; simp [mapItems]
    · rw [hs1, List.length_map, hv]; exact a.property
  split
  · apply WP.spec_bind (h.wipe_short _ hl)
    intro s1 hs1
    exact (WP.spec_ok _).mpr (key s1 hs1)
  · apply WP.spec_bind (h.wipe_all _ hl)
    intro s1 hs1
    exact (WP.spec_ok _).mpr (key s1 hs1)

theorem chunk_flatten {T : Type _} (n : Nat) (l : List (List T)) (hn : ∀ a ∈ l, a.length = n)
    (i : Nat) (hi : i < l.length) : chunk n l.flatten i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha : a.length = n := hn a (by simp)
    cases i with
    | zero => simp [chunk, ← ha]
    | succ i =>
      have := ih (fun b hb => hn b (by simp [hb])) i (by simpa using hi)
      simp only [chunk, List.flatten_cons, List.getElem_cons_succ] at this ⊢
      rw [← this, show (i + 1) * n = a.length + i * n by rw [ha]; ring, List.drop_append,
        List.drop_eq_nil_of_le (by omega : a.length ≤ a.length + i * n), List.nil_append, Nat.add_sub_cancel_left]

/-- A wipe that goes through the items of a slice of arrays, as one slice, wipes every item of every
array. -/
theorem flattened_wipe {T : Type _} {N : Std.Usize} (g : Slice T → Result (Slice T)) (f : T → T)
    (s : Slice (Array T N)) (hfit : s.length * N.val ≤ Usize.max)
    (h : ∀ t : Slice T, t.length = s.length * N.val → g t ⦃ r => r.val = t.val.map f ⦄) :
    (do
      let (t, back) ← core.slice.SliceArray.as_flattened_mut s
      let t1 ← g t
      ok (back t1)) ⦃ r => r.val = s.val.map (mapItems f) ⦄ := by
  have hlen : ((s.val.map (·.val)).flatten).length = s.length * N.val := by
    rw [List.length_flatten]
    simp [Slice.length, Function.comp_def]
  unfold core.slice.SliceArray.as_flattened_mut
  simp only [hlen, hfit, ↓reduceDIte, bind_ok]
  apply WP.spec_bind (h _ (by simpa [Slice.length] using hlen))
  intro t1 ht1
  refine (WP.spec_ok _).mpr ?_
  have ht1' : t1.val = (s.val.map (·.val)).flatten.map f := by
    rw [ht1, Slice.from_val]
  have hl1 : t1.val.length = s.val.length * N.val := by
    rw [ht1', List.length_map]; exact hlen
  simp only [hl1, ↓reduceDIte, Slice.from_val]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    apply Std.Array.ext
    have hk : k < s.val.length := by simpa using h2
    have hc := chunk_flatten N.val (s.val.map fun a => a.val.map f)
      (by intro a ha; obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; simp) k (by simpa using hk)
    have e : t1.val = (s.val.map fun a => a.val.map f).flatten := by
      rw [ht1', List.map_flatten, List.map_map]; rfl
    simp only [e]
    rw [Array.from_val, mapItems, Array.from_val]
    exact hc.trans (List.getElem_map _)

/-- An array's implementation wipes every item of one array and of a slice of them. -/
theorem array_wipes {T : Type _} {N : Std.Usize} (W : wipe.Wipe T) (f : T → T) (w : Nat)
    (h : Wipes W f w) (hN : N.val * w ≤ Usize.max) :
    Wipes (Array.Insts.Ct_wipeWipeWipe N W) (mapItems f) (N.val * max 1 w) := by
  have fit : ∀ s : Slice (Array T N), s.length * (N.val * max 1 w) ≤ Usize.max →
      s.length * N.val ≤ Usize.max ∧ s.length * N.val * w ≤ Usize.max := by
    intro s hs
    rw [← Nat.mul_assoc] at hs
    exact ⟨le_trans (Nat.le_mul_of_pos_right _ (by omega)) hs,
      le_trans (Nat.mul_le_mul_left _ (by omega)) hs⟩
  refine ⟨array_wipe W f w h hN, fun s hs => ?_, fun s hs => ?_⟩
  · exact flattened_wipe W.wipe_all f s (fit s hs).1 fun t ht =>
      h.wipe_all t (by rw [ht]; exact (fit s hs).2)
  · exact flattened_wipe W.wipe_short f s (fit s hs).1 fun t ht =>
      h.wipe_short t (by rw [ht]; exact (fit s hs).2)

/-- An option is `None` after its wipe, which wipes the value in place first. -/
theorem option_wipes {T : Type _} (W : wipe.Wipe T) (f : T → T) (w : Nat) (h : Wipes W f w) :
    Wipes (core.option.Option.Insts.Ct_wipeWipeWipe W) (fun _ => none) 1 := by
  refine default_wipes _ _ rfl rfl fun x => ?_
  show core.option.Option.Insts.Ct_wipeWipeWipe.wipe W x ⦃ _ ⦄
  cases x with
  | none => simp [core.option.Option.Insts.Ct_wipeWipeWipe.wipe, WP.spec_ok]
  | some x =>
    apply WP.spec_bind (h.wipe x)
    intro r _
    simp [WP.spec_ok]

/-- A pair's wipe wipes both values. -/
theorem pair_wipes {A B : Type _} (U : wipe.Wipe A) (V : wipe.Wipe B) (f : A → A) (g : B → B)
    (u v : Nat) (hu : Wipes U f u) (hv : Wipes V g v) :
    Wipes (Pair.Insts.Ct_wipeWipeWipe U V) (fun x => (f x.1, g x.2)) 1 := by
  refine default_wipes _ _ rfl rfl fun x => ?_
  show Pair.Insts.Ct_wipeWipeWipe.wipe U V x ⦃ _ ⦄
  apply WP.spec_bind (hu.wipe x.1)
  rintro _ rfl
  apply WP.spec_bind (hv.wipe x.2)
  rintro _ rfl
  simp [WP.spec_ok]

/-- A triple's wipe wipes its three values. -/
theorem triple_wipes {A B C : Type _} (U : wipe.Wipe A) (V : wipe.Wipe B) (W : wipe.Wipe C)
    (f : A → A) (g : B → B) (k : C → C) (u v w : Nat) (hu : Wipes U f u) (hv : Wipes V g v)
    (hw : Wipes W k w) :
    Wipes (TupleABC.Insts.Ct_wipeWipeWipe U V W) (fun x => (f x.1, g x.2.1, k x.2.2)) 1 := by
  refine default_wipes _ _ rfl rfl fun x => ?_
  show TupleABC.Insts.Ct_wipeWipeWipe.wipe U V W x ⦃ _ ⦄
  apply WP.spec_bind (hu.wipe x.1)
  rintro _ rfl
  apply WP.spec_bind (hv.wipe x.2.1)
  rintro _ rfl
  apply WP.spec_bind (hw.wipe x.2.2)
  rintro _ rfl
  simp [WP.spec_ok]

/-- A string's octets are zero after its wipe. Zeros are valid UTF-8, as `as_bytes_mut` asks of
what the wipe leaves. -/
theorem str_wipe (s : Str) :
    Str.Insts.Ct_wipeWipeWipe.wipe s ⦃ r => (r : Slice Std.U8).val =
      List.replicate (s : Slice Std.U8).val.length 0#u8 ⦄ := by
  unfold Str.Insts.Ct_wipeWipeWipe.wipe core.str.Str.as_bytes_mut
  refine WP.spec_bind (Pₘ := (· = ((s : Slice Std.U8), fun octets : Slice Std.U8 => octets)))
    ((WP.spec_ok _).mpr rfl) ?_
  rintro _ rfl
  apply WP.spec_bind (slice_wipe _ _ 1 u8_wipes s (by simpa using Slice.property s))
  intro r hr
  refine (WP.spec_ok (α := Slice Std.U8) r (p := fun r => r.val = _)).mpr ?_
  rw [hr, List.map_const']

/-! ## `Secret` -/

/-- Wiping a `Secret` wipes the value it holds. -/
theorem secret_wipes {T : Type _} (W : wipe.Wipe T) (f : T → T) (w : Nat) (h : Wipes W f w) :
    Wipes (secret.Secret.Insts.Ct_wipeWipeWipe W) f 1 := by
  refine default_wipes _ _ rfl rfl fun x => ?_
  show secret.Secret.Insts.Ct_wipeWipeWipe.wipe W x ⦃ _ ⦄
  apply WP.spec_bind (h.wipe x)
  rintro _ rfl
  simp [WP.spec_ok]

/-- Dropping a `Secret` wipes the value it holds. -/
theorem secret_drop {T : Type _} (W : wipe.Wipe T) (f : T → T) (w : Nat) (h : Wipes W f w)
    (x : secret.Secret T) :
    secret.Secret.Insts.CoreOpsDropDrop.drop W x ⦃ r => r = f x ⦄ := by
  apply WP.spec_bind (h.wipe x)
  rintro _ rfl
  simp [WP.spec_ok]

/-- `clone_from` hands the value's `clone_from` the wiped value, so an allocation it reuses holds
no older secret. -/
theorem secret_clone_from {T : Type _} (W : wipe.Wipe T) (f : T → T) (w : Nat) (h : Wipes W f w)
    (C : core.clone.Clone T) (x source : secret.Secret T) :
    secret.Secret.Insts.CoreCloneClone.clone_from W C x source = C.clone_from (f x) source := by
  unfold secret.Secret.Insts.CoreCloneClone.clone_from
  rw [eq_ok_of_spec (h.wipe x), bind_ok]
  exact Std.bind_pure _

end ct_wipe
