import AnonRpcNox.Proofs.Claim
open Aeneas Aeneas.Std Result ControlFlow

/-!
The Sphinx payload padding and the routing blocks. A reply body is the message, the marker
octet 0x80, then zeros up to the body length; unpadding finds the last marker with only zeros
after it.
-/

namespace AnonRpcNox.Sphinx
open anon_rpc_nox

theorem pad_marker : surb.PAD_MARKER = 128#u8 := by unfold surb.PAD_MARKER; rfl

/-- The padded body of a message. -/
def padded (m : List Std.U8) (k : Nat) : List Std.U8 := m ++ 128#u8 :: List.replicate k 0#u8

/-- The scan the unpadder makes: the index of the last marker, and whether a nonzero octet
follows it. -/
def scanFrom : List Std.U8 → Nat → Option Nat × Bool → Option Nat × Bool
  | [], _, s => s
  | b :: t, i, s => scanFrom t (i + 1) (if b = 128#u8 then (some i, false) else (s.1, s.2 || b != 0#u8))

theorem scan_marker_zeros (k j : Nat) (s : Option Nat × Bool) :
    scanFrom (128#u8 :: List.replicate k 0#u8) j s = (some j, false) := by
  simp only [scanFrom, if_true]
  generalize j + 1 = i
  induction k generalizing i with
  | zero => simp [scanFrom]
  | succ k ih =>
    simp only [List.replicate_succ, scanFrom]
    have : (0#u8 : Std.U8) ≠ 128#u8 := by decide
    simp only [this, if_false, bne_self_eq_false, Bool.or_false]
    exact ih (i + 1)

theorem scan_append (l1 l2 : List Std.U8) (i : Nat) (s : Option Nat × Bool) :
    scanFrom (l1 ++ l2) i s = scanFrom l2 (i + l1.length) (scanFrom l1 i s) := by
  induction l1 generalizing i s with
  | nil => simp [scanFrom]
  | cons b t ih => simp only [List.cons_append, scanFrom, ih, List.length_cons]; congr 1; omega

theorem scan_padded (m : List Std.U8) (k : Nat) :
    scanFrom (padded m k) 0 (none, false) = (some m.length, false) := by
  rw [padded, scan_append, scan_marker_zeros]; simp

theorem scan_found (l : List Std.U8) (i n : Nat) (s : Option Nat × Bool)
    (h : scanFrom l i s = (some n, false)) :
    (∃ l1 k, l = l1 ++ 128#u8 :: List.replicate k 0#u8 ∧ n = i + l1.length) ∨
      (s = (some n, false) ∧ ∃ k, l = List.replicate k 0#u8) := by
  induction l generalizing i s with
  | nil => exact Or.inr ⟨by simpa [scanFrom] using h, 0, rfl⟩
  | cons b t ih =>
    simp only [scanFrom] at h
    rcases ih _ _ h with ⟨l1, k, h1, h2⟩ | ⟨h1, k, h2⟩
    · exact Or.inl ⟨b :: l1, k, by simp [h1], by simp; omega⟩
    · by_cases hb : b = 128#u8
      · simp only [hb, if_true, Prod.mk.injEq] at h1
        have : i = n := by simpa using h1.1
        exact Or.inl ⟨[], k, by simp [hb, h2], by simp [this]⟩
      · simp only [hb, if_false, Prod.mk.injEq, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h1
        obtain ⟨h3, h4, h5⟩ := h1
        refine Or.inr ⟨by rw [Prod.ext_iff]; exact ⟨h3, h4⟩, k + 1, ?_⟩
        simp [h5, h2, List.replicate_succ]

/-- What the unpadder's scan finds is a padded body. -/
theorem scan_inverse (l : List Std.U8) (n : Nat) (h : scanFrom l 0 (none, false) = (some n, false)) :
    ∃ k, l = padded (l.take n) k ∧ n < l.length := by
  rcases scan_found l 0 n _ h with ⟨l1, k, h1, h2⟩ | ⟨h1, -⟩
  · subst h1; simp at h2; subst h2
    exact ⟨k, by simp [padded], by simp⟩
  · simp at h1

/-- The scan state the loop's two registers stand for. -/
def dec (marker : Std.Usize) (dirty : Std.U8) : Option Nat × Bool :=
  (if marker = core.num.Usize.MAX then none else some marker.val, dirty != 0#u8)

theorem wide_one_bv :
    (UScalar.wrapping_sub 0#usize (core.convert.num.FromUsizeU8.from 1#u8)).bv =
      BitVec.allOnes _ := by
  apply BitVec.eq_of_toNat_eq
  simp only [UScalar.wrapping_sub, core.convert.num.FromUsizeU8.from, BitVec.toNat_sub,
    BitVec.toNat_allOnes, BitVec.toNat_setWidth]
  have h1 : (1#u8 : Std.U8).bv.toNat = 1 := rfl
  have h0 : (0#usize : Std.Usize).bv.toNat = 0 := by simp
  rw [h1, h0]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem max_bv : core.num.Usize.MAX.bv = BitVec.allOnes _ := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_allOnes]
  have h : core.num.Usize.MAX.val = Std.Usize.max := by
    simp only [core.num.Usize.MAX, UScalar.ofNatCore_val_eq]
  exact h.trans (by simp only [Std.Usize.max, Std.Usize.numBits]; rfl)

theorem max_val : core.num.Usize.MAX.val = Std.Usize.max := by
  simp only [core.num.Usize.MAX, UScalar.ofNatCore_val_eq]

theorem wide_one : core.num.Usize.wrapping_neg (core.convert.num.FromUsizeU8.from 1#u8) =
    ok core.num.Usize.MAX := by
  simp only [core.num.Usize.wrapping_neg]
  congr 1
  rw [UScalar.eq_equiv_bv_eq, wide_one_bv]
  exact max_bv.symm

theorem marker_reg (a m : Std.Usize) :
    (a &&& core.num.Usize.MAX) ||| (m &&& ~~~core.num.Usize.MAX) = a := by
  rw [UScalar.eq_equiv_bv_eq]; simp [max_bv]

theorem keep_reg (a m : Std.Usize) :
    (a &&& UScalar.wrapping_sub 0#usize (core.convert.num.FromUsizeU8.from 0#u8)) |||
      (m &&& ~~~UScalar.wrapping_sub 0#usize (core.convert.num.FromUsizeU8.from 0#u8)) = m := by
  rw [UScalar.eq_equiv_bv_eq]
  have : (UScalar.wrapping_sub 0#usize (core.convert.num.FromUsizeU8.from 0#u8)).bv = 0#_ := by
    apply BitVec.eq_of_toNat_eq
    simp only [UScalar.wrapping_sub, core.convert.num.FromUsizeU8.from, BitVec.toNat_sub,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h1 : (0#u8 : Std.U8).bv.toNat = 0 := rfl
    have h0 : (0#usize : Std.Usize).bv.toNat = 0 := by simp
    rw [h1, h0]
    simp
  simp [this]

theorem unpad_loop_spec (body : Slice Std.U8) (marker : Std.Usize) (dirty : Std.U8)
    («at» : Std.Usize) (hat : «at».val ≤ body.length) (hd : dirty.val ≤ 1)
    (hm : marker = core.num.Usize.MAX ∨ marker.val < «at».val) :
    surb.unpadded_len_loop body marker dirty «at» ⦃ r =>
      dec r.1 r.2 = scanFrom (body.val.drop «at».val) «at».val (dec marker dirty) ∧
      (r.1 = core.num.Usize.MAX ∨ r.1.val < body.length) ∧ r.2.val ≤ 1 ⦄ := by
  unfold surb.unpadded_len_loop
  apply loop.spec_decr_nat (fun x : Std.Usize × Std.U8 × Std.Usize => body.length - x.2.2.val)
    (fun x => x.2.2.val ≤ body.length ∧ x.2.1.val ≤ 1 ∧
      (x.1 = core.num.Usize.MAX ∨ x.1.val < x.2.2.val) ∧
      scanFrom (body.val.drop x.2.2.val) x.2.2.val (dec x.1 x.2.1) =
        scanFrom (body.val.drop «at».val) «at».val (dec marker dirty))
  · rintro ⟨m, d, a⟩ ⟨ha, hd, hm, hs⟩
    simp only at ha hd hm hs
    dsimp only
    unfold surb.unpadded_len_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : a.val < body.val.length := by scalar_tac
      rw [Basic.get_usize]
      simp only [hlt', _root_.dite_true, bind_ok]
      have hdrop : body.val.drop a.val = body.val[a.val] :: body.val.drop (a.val + 1) :=
        List.drop_eq_getElem_cons hlt'
      generalize body.val[a.val] = b at hdrop
      have hmax : a.val < core.num.Usize.MAX.val := by
        have hp : body.val.length ≤ Std.Usize.max := body.property
        rw [max_val]; omega
      have hd01 : d = 0#u8 ∨ d = 1#u8 := by
        rcases (show d.val = 0 ∨ d.val = 1 by omega) with h | h
        · left; rw [UScalar.eq_equiv]; simpa using h
        · right; rw [UScalar.eq_equiv]; simpa using h
      by_cases hb : b = surb.PAD_MARKER
      · simp only [hb, decide_true, core.convert.num.FromU8Bool.from, if_true, lift, bind_ok,
          wide_one, marker_reg]
        have h8 : ~~~(core.num.U8.wrapping_sub 0#u8 1#u8) = 0#u8 := by decide
        simp only [h8]
        have hz : ∀ x : Std.U8, (x &&& 0#u8) = 0#u8 := by
          intro x; rw [UScalar.eq_equiv_bv_eq]; simp
        simp only [hz]
        have h00 : (0#u8 ||| 0#u8 : Std.U8) = 0#u8 := by decide
        simp only [h00]
        step
        refine ⟨by scalar_tac, by simp, Or.inr (by scalar_tac), ?_, by scalar_tac⟩
        rw [← hs, hdrop, at1_post]
        simp only [scanFrom, hb, pad_marker, if_true]
        have hne : a ≠ core.num.Usize.MAX := by intro e; rw [e] at hmax; omega
        simp [dec, hne]
      · simp only [hb, decide_false, core.convert.num.FromU8Bool.from, Bool.false_eq_true, if_false,
          lift, bind_ok, core.num.Usize.wrapping_neg, keep_reg]
        have h8 : ~~~(core.num.U8.wrapping_sub 0#u8 0#u8) = 255#u8 := by decide
        simp only [h8]
        step
        have hb' : ¬ b = 128#u8 := by rw [← pad_marker]; exact hb
        refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · by_cases hz : b = 0#u8
          · rcases hd01 with rfl | rfl <;> simp [hz] <;> decide
          · have hz' : (b != 0#u8) = true := by simpa using hz
            rcases hd01 with rfl | rfl <;> simp [hz, hz'] <;> decide
        · rcases hm with h | h
          · exact Or.inl h
          · exact Or.inr (by scalar_tac)
        · rw [← hs, hdrop, at1_post]
          simp only [scanFrom, hb', if_false]
          congr 1
          by_cases hz : b = 0#u8
          · rcases hd01 with rfl | rfl <;> simp [dec, hz] <;> decide
          · have hz' : (b != 0#u8) = true := by simpa using hz
            rcases hd01 with rfl | rfl <;> simp [dec, hz, hz'] <;> decide
    · simp only [WP.spec_ok]
      have hae : a.val = body.length := by scalar_tac
      have hdr : body.val.drop a.val = [] := by simp [hae, Slice.length]
      refine ⟨?_, ?_, hd⟩
      · rw [← hs, hdr]; rfl
      · rcases hm with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
  · exact ⟨hat, hd, hm, rfl⟩

theorem unpad_spec (body : Slice Std.U8) :
    surb.unpadded_len body ⦃ o =>
      (∀ u, o = some u → scanFrom body.val 0 (none, false) = (some u.val, false)) ∧
      (∀ n, scanFrom body.val 0 (none, false) = (some n, false) → ∃ u, o = some u ∧ u.val = n) ⦄ := by
  unfold surb.unpadded_len
  apply WP.spec_bind (unpad_loop_spec body core.num.Usize.MAX 0#u8 0#usize (by simp) (by simp)
    (Or.inl rfl))
  rintro ⟨m, d⟩ ⟨h1, -, h3⟩
  simp only at h1 h3
  have h0 : dec core.num.Usize.MAX 0#u8 = (none, false) := by simp [dec]
  simp only [h0] at h1
  have h1' : scanFrom body.val 0 (none, false) = dec m d := by simpa using h1.symm
  clear h1
  rw [h1']
  by_cases hm : m = core.num.Usize.MAX
  · simp [hm, dec, core.bool.Bool.then_some]
  · have hm' : m.val ≠ Std.Usize.max := by
      intro e; apply hm; rw [UScalar.eq_equiv, max_val]; exact e
    by_cases hd : d = 0#u8
    · simp [hm, hm', hd, dec, core.bool.Bool.then_some]
    · simp [hm, hd, dec, core.bool.Bool.then_some]

/-- Unpadding a padded body gives the message length. -/
theorem unpad_padded (body : Slice Std.U8) (m : List Std.U8) (k : Nat) (h : body.val = padded m k) :
    surb.unpadded_len body ⦃ o => ∃ u, o = some u ∧ u.val = m.length ⦄ :=
  WP.spec_mono (unpad_spec body) fun _ ⟨_, h2⟩ => h2 _ (by rw [h, scan_padded])

/-- What unpadding accepts is a padded body: the message, the marker, then zeros. -/
theorem unpad_inverse (body : Slice Std.U8) :
    surb.unpadded_len body ⦃ o => ∀ u, o = some u →
      u.val < body.val.length ∧ ∃ k, body.val = padded (body.val.take u.val) k ⦄ :=
  WP.spec_mono (unpad_spec body) fun _ ⟨h1, _⟩ u hu => by
    obtain ⟨k, hk, hl⟩ := scan_inverse body.val u.val (h1 u hu)
    exact ⟨hl, k, hk⟩

/-! The routing blocks: every index the construction uses is in range. -/

theorem address_at : sphinx.ADDRESS_AT ⦃ n => n.val = 34 ⦄ := by
  unfold sphinx.ADDRESS_AT sphinx.MAC_LEN; step*

theorem relay_flag_at : sphinx.RELAY_FLAG_AT ⦃ n => n.val = 127 ⦄ := by
  unfold sphinx.RELAY_FLAG_AT sphinx.SHIFT; step*

theorem routing_len_val : sphinx.ROUTING_LEN = 400#usize := by unfold sphinx.ROUTING_LEN; rfl
theorem shift_val : sphinx.SHIFT = 128#usize := by unfold sphinx.SHIFT; rfl

theorem try_u8_spec (x : Std.Usize) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x ⦃ r =>
      ∀ v, r = .Ok v → v.val = x.val ⦄ := by
  simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar]
  split <;> simp_all
  scalar_tac

theorem relay_err_spec (r : core.result.Result Std.U8 core.num.error.TryFromIntError) :
    core.result.Result.map_err
      sphinx.relay_routing.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorSphinxError r ()
      ⦃ r' => ∀ v, r' = .Ok v → r = .Ok v ⦄ := by
  cases r <;> simp [core.result.Result.map_err,
    sphinx.relay_routing.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorSphinxError,
    sphinx.relay_routing.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorSphinxError.call_once]

theorem get_mut_range_spec {T : Type} (s : Slice T) (a b : Std.Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b }
      ⦃ o _ => ∀ x, o = some x → x.length = b.val - a.val ∧ a.val ≤ b.val ∧ b.val ≤ s.length ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  split
  · simp only [WP.spec_ok, Std.WP.uncurry', Option.some.injEq]
    rintro x rfl
    rename_i h
    refine ⟨?_, by scalar_tac, by scalar_tac⟩
    simp [Slice.length]; scalar_tac
  · simp

theorem get_mut_to_spec {T : Type} (s : Slice T) (b : Std.Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := b }
      ⦃ o _ => ∀ x, o = some x → x.length = b.val ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
  split
  · simp only [WP.spec_ok, Std.WP.uncurry', Option.some.injEq]
    rintro x rfl
    simp [Slice.length]; scalar_tac
  · simp

theorem array_from_spec {N : Std.Usize} (a : Std.Array Std.U8 N) (k : Std.Usize) (h : k.val ≤ N.val) :
    core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
      { start := k } ⦃ s _ => s.length = N.val - k.val ⦄ := by
  unfold core.array.Array.index_mut
  simp only [core.ops.index.IndexMutSlice, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst]
  have hl : k.val ≤ a.to_slice.length := by simp [Std.Array.to_slice, Slice.length, a.property, h]
  apply WP.spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec _ _ hl)
  rintro ⟨s1, back⟩ ⟨_, h2, _⟩
  simp only [WP.spec_ok, Std.WP.uncurry']
  rw [h2]; simp [Std.Array.to_slice, Slice.length, a.property]

attribute [local step] address_at relay_flag_at try_u8_spec relay_err_spec get_mut_range_spec
  array_from_spec

set_option maxRecDepth 8192 in
/-- Building a relay block never panics: the address either fits or is refused. -/
theorem relay_routing_total (next : Slice Std.U8) (mac : Std.Array Std.U8 32#usize)
    (below : Std.Array Std.U8 400#usize) (v2 : Bool) :
    sphinx.relay_routing next mac below v2 ⦃ _ => True ⦄ := by
  unfold sphinx.relay_routing
  generalize Array.repeat 400#usize 0#u8 = z
  step
  step
  step
  rcases r1 with v | e
  · have hv : v.val = next.length := by
      have := r_post v (r1_post v rfl); simpa [Slice.len_val] using this
    simp only [Basic.branch_ok, bind_ok]
    have hvb := v.hBounds
    have hn : next.length < 256 := by scalar_tac
    step*
    all_goals (rw [shift_val, routing_len_val])
    all_goals (cases v2 <;> simp only [if_true, if_false, Bool.false_eq_true, bind_ok] <;> step*)
    all_goals done
  · simp

theorem mapM_wipe (l : List Std.U8) :
    l.mapM (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain).wipe = ok (l.map fun _ => 0#u8) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hf : ct_wipe.wipe.Wipe.Blanket.wipe U8.Insts.Ct_wipeWipePlain a = ok 0#u8 := rfl
    simp only [List.mapM_cons, ih, hf, List.map_cons]
    simp [pure]

theorem wipe_total {N : Std.Usize} (a : Std.Array Std.U8 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe
  rw [mapM_wipe, bind_ok]
  have : (a.val.map fun _ => (0#u8 : Std.U8)).length = N.val := by simp [a.property]
  simp [this]

theorem copy_into_total (t s : Option (Slice Std.U8)) : sphinx.copy_into t s ⦃ _ => True ⦄ := by
  unfold sphinx.copy_into
  rcases t with _ | t <;> rcases s with _ | s <;> simp only
  · simp
  · simp
  · simp
  · split
    · rename_i h
      have : t.length = s.length := by
        have := Slice.len_val t; have := Slice.len_val s; rw [h] at *; scalar_tac
      step*
    · simp

theorem xor_loop_total (s t : Slice Std.U8) («at» : Std.Usize) :
    sphinx.xor_into_loop s t «at» ⦃ _ => True ⦄ := by
  unfold sphinx.xor_into_loop
  apply loop.spec_decr_nat (fun x : Slice Std.U8 × Std.Usize => t.length + 1 - x.2.val)
    (fun x => x.1.length = t.length)
  · rintro ⟨t', a⟩ ht
    simp only at ht
    dsimp only
    unfold sphinx.xor_into_loop.body
    dsimp only
    split
    · split
      · simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
          core.slice.index.Usize.get_mut, bind_ok]
        step with Claim.get_usize_spec
        rcases t'[a]? with _ | x <;> rcases r with _ | y <;>
          simp only [bind_ok, U8.Insts.CoreOpsBitBitXorAssignShared0U8.bitxor_assign] <;> step*
        all_goals (refine ⟨?_, by scalar_tac⟩; simp [Slice.set_opt, Slice.length, List.length_set_opt] at *; scalar_tac)
      · simp
    · simp
  · rfl

theorem xor_into_total (t s : Option (Slice Std.U8)) : sphinx.xor_into t s ⦃ _ => True ⦄ := by
  unfold sphinx.xor_into
  rcases t with _ | t <;> rcases s with _ | s <;> simp only
  · simp
  · simp
  · simp
  · exact WP.spec_bind (xor_loop_total s t 0#usize) fun _ _ => by simp

theorem secrets_get_spec (sec : sphinx.Secrets) (hop : Std.Usize) :
    sphinx.Secrets.get sec hop ⦃ o => ∀ x, o = some x → hop.val < sec.len.val ∧ sec.len.val ≤ 4 ⦄ := by
  unfold sphinx.Secrets.get
  simp only [lift, bind_ok]
  rw [Basic.get_to]
  have hl : (Std.Array.to_slice sec.shared).length = 4 := by
    simp [Std.Array.to_slice, Slice.length, sec.shared.property]
  split
  · rename_i h
    simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    rw [Basic.get_usize]
    split
    · rename_i h2
      simp only [WP.spec_ok, Option.some.injEq]
      intro x _
      simp [hl] at h h2
      constructor <;> scalar_tac
    · simp
  · simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem secrets_last_total (sec : sphinx.Secrets) : sphinx.Secrets.last sec ⦃ _ => True ⦄ := by
  unfold sphinx.Secrets.last
  simp only [lift, bind_ok]
  rcases Usize.checked_sub sec.len 1#usize with _ | v
  · simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    exact WP.spec_mono (secrets_get_spec sec _) fun _ _ => trivial

theorem chacha_total (k : Std.Array Std.U8 32#usize) (n : Std.Array Std.U8 12#usize)
    (d : Slice Std.U8) : primitives.chacha20_xor k n d ⦃ _ => True ⦄ := by
  simp [primitives.chacha20_xor]

theorem derive_total (s : Std.Array Std.U8 32#usize) : sphinx.derive_keys s ⦃ _ => True ⦄ := by
  simp [sphinx.derive_keys]

theorem get_range_total (s : Slice Std.U8) (a b : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
      { start := a, «end» := b } ⦃ _ => True ⦄ := by
  rw [Basic.get_range]; simp

theorem get_from_total (s : Slice Std.U8) (a : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
      { start := a } ⦃ _ => True ⦄ := by
  rw [Basic.get_from]; simp

attribute [local step] chacha_total derive_total get_range_total get_from_total xor_into_total
  copy_into_total wipe_total secrets_get_spec secrets_last_total get_mut_to_spec

theorem filler_loop_spec (sec : sphinx.Secrets) (f : Std.Array Std.U8 400#usize)
    (relays : Std.Usize) (hr : relays.val = sec.len.val - 1) :
    sphinx.filler_loop sec f 0#usize relays 0#usize ⦃ r => r.2.val ≤ 384 ⦄ := by
  unfold sphinx.filler_loop
  apply loop.spec_decr_nat
    (fun x : Std.Array Std.U8 400#usize × Std.Usize × Std.Usize => relays.val - x.2.2.val)
    (fun x => x.2.1.val = 128 * x.2.2.val ∧ x.2.2.val ≤ 3)
  · rintro ⟨f', len, hop⟩ ⟨hl, hh⟩
    simp only at hl hh
    dsimp only
    unfold sphinx.filler_loop.body
    generalize Array.repeat 528#usize 0#u8 = z
    split
    · rename_i hlt
      apply WP.spec_bind (secrets_get_spec sec hop)
      intro o ho
      rcases o with _ | shared
      · simp only [WP.spec_ok]; omega
      · obtain ⟨h1, h2⟩ := ho shared rfl
        have hhop : hop.val ≤ 2 := by scalar_tac
        simp only [bind_ok]
        rw [routing_len_val, shift_val]
        step*
        all_goals scalar_tac
    · simp only [WP.spec_ok]; omega
  · simp

/-- The filler never panics, and covers at most three shifts, so it fits the routing block. -/
theorem filler_spec (sec : sphinx.Secrets) : sphinx.filler sec ⦃ r => r.2.val ≤ 384 ⦄ := by
  unfold sphinx.filler
  generalize Array.repeat 400#usize 0#u8 = z
  simp only [sphinx.Secrets.impl.len, bind_ok]
  rw [show lift (core.num.Usize.saturating_sub sec.len 1#usize) =
    ok (core.num.Usize.saturating_sub sec.len 1#usize) from rfl, bind_ok]
  apply WP.spec_bind (filler_loop_spec sec z _ (Basic.sat_sub_val _ _))
  rintro ⟨f1, len⟩ hl
  simp only at hl
  apply WP.spec_bind (secrets_last_total sec)
  intro o _
  split
  · rcases o with _ | last
    · simp [hl]
    · simp only [bind_ok]
      rw [routing_len_val]
      step*
  · simp [hl]

theorem final_padding_at : sphinx.FINAL_PADDING_AT ⦃ n => n.val = 2 ⦄ := by
  unfold sphinx.FINAL_PADDING_AT sphinx.FINAL_FLAG_AT; step*

theorem final_fill_eq_total (a b : sphinx.FinalFill) :
    sphinx.FinalFill.Insts.CoreCmpPartialEqFinalFill.eq a b ⦃ _ => True ⦄ := by
  simp [sphinx.FinalFill.Insts.CoreCmpPartialEqFinalFill.eq]

attribute [local step] final_padding_at final_fill_eq_total

/-- Building the final block never panics, given a filler that fits the routing block
and an entropy source that does not fail. -/
theorem final_routing_total {E : Type} (inst : rng.Entropy E) (filler : Slice Std.U8) (v2 : Bool)
    (fill : sphinx.FinalFill) (entropy : E) (hf : filler.length ≤ 400)
    (he : ∀ e s, inst.fill e s ⦃ _ => True ⦄) :
    sphinx.final_routing inst filler v2 fill entropy ⦃ _ => True ⦄ := by
  unfold sphinx.final_routing
  generalize Array.repeat 400#usize 0#u8 = z
  rw [routing_len_val, show sphinx.FINAL_FLAG_AT = 1#usize by unfold sphinx.FINAL_FLAG_AT; rfl]
  have hl := Slice.len_val filler
  step
  apply WP.spec_bind (Pₘ := fun (_ : Std.Array Std.U8 400#usize) => True)
  · cases v2 <;> simp only [Bool.false_eq_true, if_true, if_false] <;> step*
  intro routing1 _
  step*
  have hc : ∀ (r : Std.Array Std.U8 400#usize) (e : E),
      (do
        let (s, back) ← lift r.to_slice_mut
        let (o, gb) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
          { start := filler_start, «end» := 400#usize }
        let o1 ← sphinx.copy_into o (some filler)
        ok (back (gb o1), e)) ⦃ _ => True ⦄ := by
    intro r e
    simp only [lift, Array.to_slice_mut, bind_ok]
    apply WP.spec_bind (get_mut_range_spec _ _ _)
    rintro ⟨o, gb⟩ _
    try simp only
    exact WP.spec_bind (copy_into_total _ _) fun _ _ => by simp
  apply WP.spec_bind (Pₘ := fun (_ : E × Std.Array Std.U8 400#usize) => True)
  · split
    · step*
    · simp
  · rintro ⟨e1, r2⟩ _
    exact hc r2 e1

end AnonRpcNox.Sphinx