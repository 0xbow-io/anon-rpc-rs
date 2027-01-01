/-
`sphinx::header` never panics: every slice split, copy and xor it makes stays inside its buffer,
and every helper it calls returns, for any generator, route, delays and destination.
-/
import AnonRpcNym.Proofs.Address
import AnonRpcNym.Proofs.Sphinx
import X25519.Proofs.UnclampedX25519
import X25519.Proofs.LadderX25519
open Aeneas Aeneas.Std Result

namespace AnonRpcNym.SphinxHeader
open anon_rpc_nym AnonRpcNym.Proofs AnonRpcNym.Address

@[step] theorem version_spec : lift sphinx.VERSION.to_slice ⦃ s => s.length = 3 ⦄ := by
  simp [lift, sphinx.VERSION, Slice.length, Array.val_to_slice, WP.spec_ok]

@[step] theorem hop_len_spec : sphinx.HOP_LEN ⦃ n => n.val = 60 ⦄ := by
  unfold sphinx.HOP_LEN sphinx.ADDRESS_LEN sphinx.MAC_LEN
  have : (Slice.len sphinx.VERSION.to_slice).val = 3 := by
    simp [Slice.len, sphinx.VERSION, Array.val_to_slice]
  simp only [lift, Std.bind_ok]
  step*

@[step] theorem routing_len_spec : sphinx.ROUTING_LEN ⦃ n => n.val = 300 ⦄ := by
  unfold sphinx.ROUTING_LEN sphinx.PATH_MAX
  step*

@[step] theorem keystream_len_spec : sphinx.KEYSTREAM_LEN ⦃ n => n.val = 360 ⦄ := by
  unfold sphinx.KEYSTREAM_LEN
  step*

@[step] theorem filler_len_spec : sphinx.FILLER_LEN ⦃ n => n.val = 180 ⦄ := by
  unfold sphinx.FILLER_LEN sphinx.HOPS
  step*

@[step] theorem final_len_spec : sphinx.FINAL_LEN ⦃ n => n.val = 120 ⦄ := by
  unfold sphinx.FINAL_LEN
  step*

theorem mapM_ok {α β : Type} (f : α → Result β) (y : β) (hf : ∀ x, f x = ok y) (l : List α) :
    l.mapM f = ok (List.replicate l.length y) := by
  have : ∀ acc, List.mapM.loop f l acc = ok (acc.reverse ++ List.replicate l.length y) := by
    intro acc
    induction l generalizing acc with
    | nil => simp [List.mapM.loop, pure]
    | cons x xs ih =>
      simp [List.mapM.loop, hf, bind_tc_ok, ih, List.reverse_cons, List.append_assoc,
        List.replicate_succ]
  simp [List.mapM, this]

@[step] theorem wipe_spec {N : Std.Usize} (a : Array Std.U8 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe
  rw [mapM_ok (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain).wipe 0#u8 (fun _ => rfl)]
  simp only [Std.bind_ok, List.length_replicate]
  rw [dif_pos (by simp)]
  simp [WP.spec_ok]

@[step] theorem part_spec (N : Std.Usize) (e : Array Std.U8 288#usize) (at_ : Std.Usize)
    (h : at_.val + N.val ≤ 288) : sphinx.part N e at_ ⦃ _ => True ⦄ := by
  unfold sphinx.part
  simp only [lift_to_slice, lift_to_slice_mut, Std.bind_ok]
  have hl : e.to_slice.length = 288 := by simp [Slice.length, Array.val_to_slice]
  have : (Array.repeat N (0#u8 : Std.U8)).to_slice.length = N.val := by
    simp [Slice.length, Array.val_to_slice, Array.repeat_val]
  step*

/-- The chain stays a valid scalar. -/
def Chain (c : x25519.unclamped.ClampedChain) : Prop := ∃ m, ecc_25519.scalar.SRepr c m

@[step] theorem chain_new_spec (k : Array Std.U8 32#usize) :
    anon_rpc_nym.x25519.unclamped.ClampedChain.new k ⦃ c => Chain c ⦄ := by
  unfold anon_rpc_nym.x25519.unclamped.ClampedChain.new
  exact WP.spec_mono (_root_.x25519.clamped_chain_new_spec k) (fun c h => ⟨_, h⟩)

@[step] theorem chain_blind_spec (c : x25519.unclamped.ClampedChain) (hc : Chain c)
    (f : Array Std.U8 32#usize) :
    anon_rpc_nym.x25519.unclamped.ClampedChain.blind c f ⦃ c' => Chain c' ⦄ := by
  obtain ⟨m, hm⟩ := hc
  unfold anon_rpc_nym.x25519.unclamped.ClampedChain.blind
  exact WP.spec_mono (_root_.x25519.clamped_chain_blind_spec c m hm f) (fun c h => ⟨_, h⟩)

@[step] theorem chain_x25519_spec (c : x25519.unclamped.ClampedChain) (hc : Chain c)
    (u : Array Std.U8 32#usize) :
    anon_rpc_nym.x25519.unclamped.ClampedChain.x25519 c u ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := hc
  unfold anon_rpc_nym.x25519.unclamped.ClampedChain.x25519
  exact WP.spec_mono (_root_.x25519.clamped_chain_x25519_spec c m hm u) (fun _ _ => trivial)

@[step] theorem base_spec (k : Array Std.U8 32#usize) : anon_rpc_nym.x25519.x25519_base k ⦃ _ => True ⦄ := by
  unfold anon_rpc_nym.x25519.x25519_base
  exact WP.spec_mono (_root_.x25519.x25519_base_spec k) (fun _ _ => trivial)

@[step] theorem expand_spec (s : Array Std.U8 32#usize) (o : Array Std.U8 288#usize) :
    sphinx.expand s o ⦃ _ => True ⦄ := by
  simp [sphinx.expand, WP.spec_ok]

@[step] theorem hop_key_spec (c : x25519.unclamped.ClampedChain) (hc : Chain c) (hop : sphinx.Hop) :
    sphinx.hop_key c hop ⦃ _ c' => Chain c' ⦄ := by
  unfold sphinx.hop_key sphinx.BLINDING_AT crypt.STREAM_KEY_LEN sphinx.MAC_LEN
  step*

@[step] theorem hop_keys_spec (route : Array sphinx.Hop 4#usize) (secret : Array Std.U8 32#usize) :
    sphinx.hop_keys route secret ⦃ _ => True ⦄ := by
  unfold sphinx.hop_keys
  step*

@[step] theorem stream_spec (k : Array Std.U8 16#usize) (d : Slice Std.U8) :
    crypt.stream k d ⦃ d' => d'.length = d.length ⦄ := by
  simp only [crypt.stream, WP.spec_ok, Slice.length, Slice.from_val]
  exact (crypt.streamed k d).property

theorem loop0_spec (keys : Array sphinx.HopKeys 4#usize)
    (streams : Array (Array Std.U8 360#usize) 4#usize) (index : Std.Usize) :
    sphinx.header_loop0 keys streams index ⦃ _ => True ⦄ := by
  unfold sphinx.header_loop0
  apply loop.spec_decr_nat (fun (p : Array (Array Std.U8 360#usize) 4#usize × Std.Usize) =>
    4 - p.2.val) (fun _ => True)
  · rintro ⟨st, i⟩ -
    unfold sphinx.header_loop0.body sphinx.HOPS
    simp only [lift_to_slice, lift_to_slice_mut, Std.bind_ok]
    by_cases hi : i.val < 4
    · rw [if_pos (by scalar_tac)]
      have hl : st.to_slice.length = 4 := by simp [Slice.length, Array.val_to_slice]
      have hk : keys.to_slice.length = 4 := by simp [Slice.length, Array.val_to_slice]
      step*
      subst o_post o1_post
      simp only [lift_to_slice_mut, Std.bind_ok]
      step*
    · rw [if_neg (by scalar_tac)]
      simp [WP.spec_ok]
  · trivial

theorem set_opt_len {α : Type} (t : Slice α) (i : Std.Usize) (o : Option α) :
    (t.set_opt i o).length = t.length := by
  cases o <;> simp [Slice.set_opt, Slice.length]

theorem xor_loop_spec (to_ from_ : Slice Std.U8) (index : Std.Usize) (h : to_.length = from_.length) :
    sphinx.xor_loop to_ from_ index ⦃ r => r.length = to_.length ⦄ := by
  unfold sphinx.xor_loop
  apply loop.spec_decr_nat (fun (p : Slice Std.U8 × Std.Usize) => p.1.length - p.2.val)
    (fun p => p.1.length = to_.length)
  · rintro ⟨t, i⟩ ht
    simp only at ht
    unfold sphinx.xor_loop.body
    dsimp only
    by_cases hi : i.val < t.length
    · rw [if_pos (by simp [Slice.len, Slice.length] at hi ⊢; scalar_tac)]
      step*
      subst o_post o1_post
      simp only [lift, Std.bind_ok]
      step*
      rw [get_mut_back_post, set_opt_len]
      omega
    · rw [if_neg (by simp [Slice.len, Slice.length] at hi ⊢; scalar_tac)]
      simp only [WP.spec_ok]
      exact ht
  · rfl

@[step] theorem xor_spec (to_ from_ : Slice Std.U8) (h : to_.length = from_.length) :
    sphinx.xor to_ from_ ⦃ r => r.length = to_.length ⦄ := by
  unfold sphinx.xor
  have := xor_loop_spec to_ from_ 0#usize h
  step*

theorem filler_loop_spec (streams : Array (Array Std.U8 360#usize) 4#usize)
    (f : Array Std.U8 180#usize) (index : Std.Usize) :
    sphinx.filler_loop streams f index ⦃ _ => True ⦄ := by
  unfold sphinx.filler_loop
  apply loop.spec_decr_nat (fun (p : Array Std.U8 180#usize × Std.Usize) => 3 - p.2.val)
    (fun _ => True)
  · rintro ⟨fl, idx⟩ -
    unfold sphinx.filler_loop.body sphinx.HOPS
    dsimp only
    simp only [lift_to_slice, lift_to_slice_mut, Std.bind_ok]
    have hl : streams.to_slice.length = 4 := by simp [Slice.length, Array.val_to_slice]
    have h1 : fl.to_slice.length = 180 := by simp [Slice.length, Array.val_to_slice]
    step*
    subst o_post
    have h2 : ∀ (st : Array Std.U8 360#usize), st.to_slice.length = 360 := by
      intro st; simp [Slice.length, Array.val_to_slice]
    have h3 := h2 (streams.to_slice.val[idx.val]'(by simp [Slice.length] at hl; scalar_tac))
    step*
    rename_i len hlen x hx0 hx1 hx2 hx3 hx4
    obtain ⟨⟨head, s2⟩, back⟩ := x
    dsimp only at *
    step*
    obtain ⟨a, tl⟩ := x
    try dsimp only at *
    step*
    all_goals try omega
    all_goals done
  · trivial

@[step] theorem filler_spec (streams : Array (Array Std.U8 360#usize) 4#usize) :
    sphinx.filler streams ⦃ _ => True ⦄ := by
  unfold sphinx.filler
  exact filler_loop_spec _ _ _

@[step] theorem mac_spec (k : Array Std.U8 16#usize) (r : Array Std.U8 300#usize) :
    sphinx.mac k r ⦃ _ => True ⦄ := by
  unfold sphinx.mac sphinx.hmac_sha256 sphinx.MAC_LEN
  simp only [lift_to_slice, lift_to_slice_mut, Std.bind_ok]
  have h1 : (sphinx.hmacOf k r).to_slice.length = 32 := by simp [Slice.length, Array.val_to_slice]
  have h2 : (Array.repeat 16#usize (0#u8 : Std.U8)).to_slice.length = 16 := by
    simp [Slice.length, Array.val_to_slice, Array.repeat_val]
  step*

@[step] theorem fill_spec (g : rng.Drbg) (out : Slice Std.U8) :
    rng.Drbg.fill g out ⦃ _ s => s.length = out.length ⦄ := by
  simp only [rng.Drbg.fill, WP.spec_ok, WP.uncurry', Slice.length, Slice.from_val]
  exact (rng.Drbg.next g out.val.length).1.property

@[scalar_tac_simps] theorem to_slice_len {α : Type} {n : Std.Usize} (a : Array α n) :
    a.to_slice.length = n.val := by simp [Slice.length, Array.val_to_slice]

@[step] theorem final_hop_spec (g : rng.Drbg) (dest : Array Std.U8 32#usize)
    (stream : Array Std.U8 360#usize) (filler : Array Std.U8 180#usize) :
    sphinx.final_hop g dest stream filler ⦃ _ => True ⦄ := by
  unfold sphinx.final_hop sphinx.FINAL_HOP wire.Writer.new wire.Writer.finish
  simp only [lift_to_slice, lift_to_slice_mut, Std.bind_ok]
  step*
  · simp only [to_slice_len] at *
    have e4 := writer4_post1 { rest := s6 } (by simp only [to_slice_len] at *; scalar_tac)
    have e3 := writer3_post1 _ (by rw [e4.2]; scalar_tac)
    have e2 := writer2_post1 _ (by rw [e3.2]; scalar_tac)
    have e1 := writer1_post1 _ (by rw [e2.2]; scalar_tac)
    rw [e1.2]
    scalar_tac
  all_goals done

@[step] theorem copy_within_spec (s : Slice Std.U8) (e d : Std.Usize)
    (h1 : e.val ≤ s.length) (h2 : d.val + e.val ≤ s.length) :
    core.slice.Slice.copy_within (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.Usize)
      core.marker.CopyU8 s { «end» := e } d ⦃ s' => s'.length = s.length ⦄ := by
  unfold core.slice.Slice.copy_within
  simp only [core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound, Std.bind_ok]
  have hc : startIndex .Unbounded ≤ endIndex s.length (.Excluded e) ∧
      endIndex s.length (.Excluded e) ≤ s.length ∧
      d.val + (endIndex s.length (.Excluded e) - startIndex .Unbounded) ≤ s.length := by
    simp only [startIndex, endIndex]; omega
  rw [dif_pos hc]
  simp only [WP.spec_ok, Slice.from_val, Slice.length, List.length_append, List.length_take,
    List.length_drop, startIndex, endIndex]
  have : s.length = s.val.length := rfl
  omega

@[step] theorem lift_to_slice_spec {n : Std.Usize} (a : Array Std.U8 n) :
    lift a.to_slice ⦃ s => s = a.to_slice ∧ s.length = n.val ⦄ := by
  simp [lift, WP.spec_ok, Slice.length, Array.val_to_slice]

@[step] theorem lift_to_slice_mut_spec {n : Std.Usize} (a : Array Std.U8 n) :
    lift a.to_slice_mut ⦃ s back => s = a.to_slice ∧ s.length = n.val ∧ back = a.from_slice ⦄ := by
  simp [lift, Array.to_slice_mut, WP.spec_ok, WP.uncurry', Slice.length, Array.val_to_slice]

@[step] theorem wrap_spec (routing : Array Std.U8 300#usize) (next : Array Std.U8 32#usize)
    (delay : Std.U64) (tag : Array Std.U8 16#usize) (stream : Array Std.U8 360#usize) :
    sphinx.wrap routing next delay tag stream ⦃ _ => True ⦄ := by
  unfold sphinx.wrap sphinx.FORWARD_HOP wire.Writer.new
  simp only [Std.bind_ok,
    show ∀ x, lift (core.num.U64.to_be_bytes x) = ok (core.num.U64.to_be_bytes x) from fun _ => rfl]
  step*
  all_goals try omega
  all_goals done

theorem loop1_spec (route : Array sphinx.Hop 4#usize) (delays : Array Std.U64 4#usize)
    (keys : Array sphinx.HopKeys 4#usize) (streams : Array (Array Std.U8 360#usize) 4#usize)
    (routing : Array Std.U8 300#usize) (tag : Array Std.U8 16#usize) (hop : Std.Usize)
    (h : hop.val ≤ 3) :
    sphinx.header_loop1 route delays keys streams routing tag hop ⦃ _ => True ⦄ := by
  unfold sphinx.header_loop1
  apply loop.spec_decr_nat
    (fun (p : Array Std.U8 300#usize × Array Std.U8 16#usize × Std.Usize) => p.2.2.val)
    (fun p => p.2.2.val ≤ 3)
  · rintro ⟨r, t, hp⟩ hh
    simp only at hh
    unfold sphinx.header_loop1.body
    dsimp only
    step*
    all_goals first | omega | (subst_vars; step*) | skip
    all_goals done
  · exact h

theorem slice_get_mut_none {T : Type} (s : Slice T) (i : Std.Usize) (h : s.length ≤ i.val) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i
      ⦃ o _ => o = none ⦄ := by
  simp [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq,
    List.getElem?_eq_none_iff.mpr h]

theorem loop2_spec (streams : Array (Array Std.U8 360#usize) 4#usize) (index : Std.Usize)
    (h : index.val ≤ 4) : sphinx.header_loop2 streams index ⦃ _ => True ⦄ := by
  unfold sphinx.header_loop2
  apply loop.spec_decr_nat (fun (p : Array (Array Std.U8 360#usize) 4#usize × Std.Usize) =>
    4 - p.2.val) (fun p => p.2.val ≤ 4)
  · rintro ⟨st, i⟩ hi
    simp only at hi
    unfold sphinx.header_loop2.body
    dsimp only
    step
    by_cases hlt : i.val < 4
    · step*
    · have hn := slice_get_mut_none s i (by
        have e : s.val.length = 4 := by rw [s_post]; simp
        show s.val.length ≤ i.val
        omega)
      step
      subst_vars
      simp [WP.spec_ok]
  · exact h

/-- `header` returns for every generator, route, delays, destination and output buffer: no slice
index, split, copy or xor in it leaves its buffer. -/
theorem header_total (drbg : rng.Drbg) (route : Array sphinx.Hop 4#usize)
    (delays : Array Std.U64 4#usize) (destination : Array Std.U8 32#usize)
    (out : Array Std.U8 348#usize) :
    sphinx.header drbg route delays destination out ⦃ _ => True ⦄ := by
  unfold sphinx.header sphinx.HOPS wire.Writer.new
  simp only [rng.Drbg.array, Std.bind_ok]
  have l0 := loop0_spec
  have l1 := loop1_spec route delays
  have l2 := loop2_spec
  step*
  all_goals try omega
  all_goals done

end AnonRpcNym.SphinxHeader
