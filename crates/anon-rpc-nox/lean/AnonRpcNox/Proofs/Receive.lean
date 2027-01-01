import AnonRpcNox.Proofs.Basic
open Aeneas Aeneas.Std Result ControlFlow

namespace AnonRpcNox.Receive
open anon_rpc_nox

/-- The octets of `S` from `a` up to `b`. -/
def seg (S : List Std.U8) (a b : Nat) : List Std.U8 := (S.drop a).take (b - a)

/-- A part cut from `S`: the octets of `S` at `o`, as many as `d` holds. -/
def Part (S : List Std.U8) (o : Nat) (d : List Std.U8) : Prop :=
  o + d.length ≤ S.length ∧ d = seg S o (o + d.length)

@[step] theorem inbox_max_spec : tunnel.INBOX_MAX ⦃ n => n.val = 1048576 ⦄ := by
  unfold tunnel.INBOX_MAX
  step*
  all_goals rcases System.Platform.numBits_eq with h | h <;> simp_all [Usize.size, Usize.numBits]

theorem seg_self (S : List Std.U8) (a : Nat) : seg S a a = [] := by simp [seg]

theorem seg_drop (S : List Std.U8) (a b k : Nat) : (seg S a b).drop k = seg S (a + k) b := by
  simp only [seg, List.drop_take, List.drop_drop]
  rw [show b - a - k = b - (a + k) by omega]

theorem seg_take (S : List Std.U8) (a b k : Nat) (h : a + k ≤ b) :
    (seg S a b).take k = seg S a (a + k) := by
  simp only [seg, List.take_take]
  congr 1
  omega

theorem seg_length (S : List Std.U8) (a b : Nat) (h : b ≤ S.length) :
    (seg S a b).length = b - a := by
  simp only [seg, List.length_take, List.length_drop]
  omega

theorem seg_append (S : List Std.U8) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    seg S a b ++ seg S b c = seg S a c := by
  simp only [seg]
  have hc : c - a = (b - a) + (c - b) := by omega
  rw [hc, List.take_add, List.drop_drop]
  congr 3
  omega

theorem accept_spec (S : List Std.U8) (delivered offset : Std.U64)
    (inbox : alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global)
    (data : Slice Std.U8) (hS : S.length ≤ Std.U64.max) (hle : offset.val ≤ delivered.val)
    (hd : delivered.val ≤ S.length) (hp : Part S offset.val data.val)
    (hq : inbox.val.length ≤ 1048576) :
    tunnel.receive.accept delivered inbox offset data ⦃ r =>
      delivered.val ≤ r.1.val ∧ r.1.val ≤ S.length ∧
      r.2.val = inbox.val ++ seg S delivered.val r.1.val ∧ r.2.val.length ≤ 1048576 ⦄ := by
  obtain ⟨hpl, hpe⟩ := hp
  have hlen : (UScalar.cast .U64 data.len).val = data.val.length := by
    rw [Basic.u64_of_usize_val]; simp
  have hend : (core.num.U64.saturating_add offset (UScalar.cast .U64 data.len)).val =
      offset.val + data.val.length := by
    rw [Basic.sat_add_val _ _ (by rw [hlen]; omega), hlen]
  unfold tunnel.receive.accept
  simp only [lift, bind_ok]
  split
  · simp only [WP.spec_ok]
    exact ⟨le_refl _, hd, by simp [seg_self], hq⟩
  · rename_i hc
    have hc' : delivered.val < offset.val + data.val.length := by
      have : ¬ (core.num.U64.saturating_add offset (UScalar.cast .U64 data.len)).val ≤
          delivered.val := hc
      omega
    have hdl := data.property
    step
    have hi2 : i2.val ≤ Std.Usize.max := by rw [i2_post]; omega
    obtain ⟨skip, hskv, hsk⟩ := Basic.usize_of_u64_ex i2 hi2
    obtain ⟨qlen, hqv, hql⟩ := Basic.deque_len_ex inbox
    rw [hsk]
    simp only [bind_ok, core.result.Result.unwrap_or]
    rw [Basic.get_from]
    have hskle : skip.val ≤ data.length := by show skip.val ≤ data.val.length; omega
    simp only [bind_ok, hskle, ite_true, core.option.Option.unwrap_or]
    rw [hql]
    simp only [bind_ok]
    step
    have htk := core.cmp.impls.OrdUsize.min_val (data.drop skip).len
      (core.num.Usize.saturating_sub i4 qlen)
    generalize core.cmp.impls.OrdUsize.min (data.drop skip).len
      (core.num.Usize.saturating_sub i4 qlen) = take at htk ⊢
    rw [Slice.len_val, Basic.sat_sub_val] at htk
    have hdrop : (data.drop skip).val = seg S delivered.val (offset.val + data.val.length) := by
      rw [Slice.getElem!_val_drop]
      conv => lhs; rw [hpe]
      rw [seg_drop, hskv, i2_post]
      congr 1; omega
    have hdl2 : (data.drop skip).length = offset.val + data.val.length - delivered.val := by
      simp only [Slice.length, hdrop]; rw [seg_length _ _ _ hpl]
    rw [Basic.get_to]
    have htle : take.val ≤ (data.drop skip).length := by rw [htk]; omega
    simp only [htle, _root_.dite_true, bind_ok]
    have hbl : (List.slice 0 take.val (data.drop skip).val).length ≤ take.val := by
      rw [List.slice_zero_j, List.length_take]; omega
    have hcast := Basic.u64_of_usize_val take
    have hmax := Basic.usize_max_ge
    step with Basic.append_spec
    have hov : delivered.val + (UScalar.cast .U64 take).val ≤ Std.U64.max := by rw [hcast]; omega
    step
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [inbox1_post, Slice.from_val, List.slice_zero_j, hdrop, seg_take _ _ _ _ (by omega)]
      congr 2; omega
    · rw [inbox1_post, List.length_append, Slice.from_val]
      omega

/-- Every held part is a part of `S`. -/
def HeldOk (S : List Std.U8) (held : List (Std.U64 × alloc.vec.Vec Std.U8)) : Prop :=
  ∀ p ∈ held, Part S p.1.val p.2.val

theorem holds_spec (held : Slice (Std.U64 × alloc.vec.Vec Std.U8)) (offset : Std.U64) :
    tunnel.receive.holds held offset ⦃ _ => True ⦄ := by
  unfold tunnel.receive.holds tunnel.receive.holds_loop
  apply loop.spec_decr_nat (fun i => held.length - i.val) (fun i => i.val ≤ held.length)
  · intro i hi
    unfold tunnel.receive.holds_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < held.length := by scalar_tac
      rw [Basic.get_usize]
      simp only [bind_ok, hlt', _root_.dite_true]
      generalize (held.val)[i.val]'hlt' = p
      obtain ⟨st, pt⟩ := p
      by_cases h : st = offset
      · simp [h]
      · simp [h]
        step
        have e : held.length = held.val.length := rfl
        omega
    · simp
  · simp

theorem mem_swap_remove {α : Type} (l : List α) (i : Nat) (hi : i < l.length) (x : α)
    (hx : x ∈ (l.set i (l[l.length - 1]'(by omega))).dropLast) : x ∈ l := by
  have hm := List.mem_of_mem_dropLast hx
  rcases List.mem_or_eq_of_mem_set hm with h | h
  · exact h
  · rw [h]; exact List.getElem_mem _

theorem place_loop_spec (S : List Std.U8) (hS : S.length ≤ Std.U64.max) (d0 : Std.U64)
    (q0 : List Std.U8) (d : Std.U64)
    (q : alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global)
    (held : alloc.vec.Vec (Std.U64 × alloc.vec.Vec Std.U8)) (i : Std.Usize)
    (h1 : d0.val ≤ d.val) (h2 : d.val ≤ S.length) (h3 : q.val = q0 ++ seg S d0.val d.val)
    (h4 : q.val.length ≤ 1048576) (h5 : HeldOk S held.val) (h6 : held.val.length ≤ 64)
    (h7 : i.val ≤ held.val.length) :
    tunnel.receive.place_loop d q held i ⦃ r =>
      d0.val ≤ r.1.val ∧ r.1.val ≤ S.length ∧ r.2.1.val = q0 ++ seg S d0.val r.1.val ∧
      r.2.1.val.length ≤ 1048576 ∧ HeldOk S r.2.2.val ∧ r.2.2.val.length ≤ 64 ⦄ := by
  unfold tunnel.receive.place_loop
  apply loop.spec_decr_nat
    (fun (x : Std.U64 × alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global ×
      alloc.vec.Vec (Std.U64 × alloc.vec.Vec Std.U8) × Std.Usize) =>
        x.2.2.1.val.length * 100 + (x.2.2.1.val.length - x.2.2.2.val))
    (fun x => d0.val ≤ x.1.val ∧ x.1.val ≤ S.length ∧ x.2.1.val = q0 ++ seg S d0.val x.1.val ∧
      x.2.1.val.length ≤ 1048576 ∧ HeldOk S x.2.2.1.val ∧ x.2.2.1.val.length ≤ 64 ∧
      x.2.2.2.val ≤ x.2.2.1.val.length)
  · rintro ⟨d, q, held, i⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only at h1 h2 h3 h4 h5 h6 h7
    unfold tunnel.receive.place_loop.body
    simp only
    split
    · rename_i hlt
      have hlt' : i.val < held.val.length := by scalar_tac
      rw [Basic.get_usize]
      simp only [bind_ok, alloc.vec.Vec.deref, Slice.from_val, Slice.length, hlt', _root_.dite_true]
      have hp := h5 _ (List.getElem_mem hlt')
      generalize hpe : (held.val)[i.val]'hlt' = p at hp
      obtain ⟨st, pt⟩ := p
      try dsimp only
      by_cases hready : st ≤ d
      · have hready' : st.val ≤ d.val := by scalar_tac
        have hpa : Part S st.val (Slice.from pt.val pt.property).val := by
          simp only at hp; simpa using hp
        simp [hready', alloc.vec.Vec.swap_remove, hlt', hpe]
        step with accept_spec S d st q (Slice.from pt.val pt.property) hS hready' h2 hpa h4
        have ha1 := delivered1_post
        have ha2 := delivered1_post1
        have ha3 := delivered1_post2
        have ha4 := delivered1_post3
        refine ⟨by omega, ha2, ?_, ha4, ?_, ?_, by simp, ?_⟩
        · rw [ha3, h3, List.append_assoc, seg_append _ _ _ _ h1 ha1]
        · intro x hx
          simp only [alloc.vec.Vec.from_val] at hx
          exact h5 x (mem_swap_remove _ _ hlt' x hx)
        · simp only [alloc.vec.Vec.from_val, List.length_dropLast, List.length_set]
          omega
        · simp only [alloc.vec.Vec.from_val, List.length_dropLast, List.length_set]
          omega
      · have hnr : ¬ st.val ≤ d.val := by scalar_tac
        simp [hnr]
        step
        exact ⟨h1, h2, h3, h4, h5, h6, by scalar_tac, by scalar_tac⟩
    · simp only [WP.spec_ok]
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem held_max_val : tunnel.HELD_MAX.val = 64 := by
  unfold tunnel.HELD_MAX
  simp

theorem take_seg (S : List Std.U8) (a b : Nat) (h : a ≤ b) : S.take a ++ seg S a b = S.take b := by
  simp only [seg]
  rw [show b = a + (b - a) by omega, List.take_add]
  congr 2
  omega

/-- The receive state for the stream `S`: the reader has the first `delivered` octets of `S`, each
once and in order; every held part is a part of `S`; there are at most `HELD_MAX` held parts and at
most `INBOX_MAX` octets waiting for the reader. -/
structure Inv (S : List Std.U8) (delivered : Std.U64)
    (inbox : alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global)
    (held : alloc.vec.Vec (Std.U64 × alloc.vec.Vec Std.U8)) (read : List Std.U8) : Prop where
  bound : delivered.val ≤ S.length
  stream : read ++ inbox.val = S.take delivered.val
  parts : HeldOk S held.val
  held_le : held.val.length ≤ 64
  inbox_le : inbox.val.length ≤ 1048576

/-- One part placed into a valid state keeps it valid, and `delivered` does not fall. `read` is
what the reader has already drained from the inbox. -/
theorem place_spec (S : List Std.U8) (hS : S.length ≤ Std.U64.max) (read : List Std.U8)
    (delivered : Std.U64)
    (inbox : alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global)
    (held : alloc.vec.Vec (Std.U64 × alloc.vec.Vec Std.U8)) (offset : Std.U64) (data : Slice Std.U8)
    (hi : Inv S delivered inbox held read) (hp : Part S offset.val data.val) :
    tunnel.receive.place delivered inbox held offset data ⦃ r =>
      delivered.val ≤ r.1.val ∧ Inv S r.1 r.2.1 r.2.2 read ⦄ := by
  obtain ⟨hb, hs, hh, hl, hq⟩ := hi
  unfold tunnel.receive.place
  step
  split
  · simp only [WP.spec_ok]; exact ⟨le_refl _, hb, hs, hh, hl, hq⟩
  · split
    · step with holds_spec
      split
      · simp only [WP.spec_ok]; exact ⟨le_refl _, hb, hs, hh, hl, hq⟩
      · split
        · rename_i hlt
          have hlt' : held.val.length < 64 := by
            have := held_max_val; scalar_tac
          step
          step
          refine ⟨le_refl _, hb, hs, ?_, ?_, hq⟩
          · intro x hx
            simp only [held1_post, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hh x hx
            · simp only [alloc.vec.Vec.val, ← data_post]; exact hp
          · simp only [held1_post, List.length_append, List.length_singleton]
            scalar_tac
        · simp only [WP.spec_ok]; exact ⟨le_refl _, hb, hs, hh, hl, hq⟩
    · rename_i hle
      have hle' : offset.val ≤ delivered.val := by scalar_tac
      step with accept_spec S delivered offset inbox data hS hle' hb hp hq
      have hq0 : inbox.val = (S.take delivered.val).drop read.length := by
        rw [← hs]; simp
      apply WP.spec_mono (place_loop_spec S hS delivered inbox.val delivered1 inbox1 held 0#usize
        (by assumption) (by assumption) (by assumption) (by assumption) hh hl (by simp))
      rintro ⟨d', q', h'⟩ ⟨r1, r2, r3, r4, r5, r6⟩
      refine ⟨r1, r2, ?_, r5, r6, r4⟩
      simp only at r3 ⊢
      rw [r3, ← List.append_assoc, hs, take_seg _ _ _ r1]

/-- The receive state: `delivered`, the inbox and the held parts. -/
abbrev State := Std.U64 × alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global ×
  alloc.vec.Vec (Std.U64 × alloc.vec.Vec Std.U8)

/-- `place` applied to each part in turn. -/
def placeAll : State → List (Std.U64 × Slice Std.U8) → Result State
  | st, [] => ok st
  | st, p :: ps => do
    let st' ← tunnel.receive.place st.1 st.2.1 st.2.2 p.1 p.2
    placeAll st' ps

theorem placeAll_spec (S : List Std.U8) (hS : S.length ≤ Std.U64.max) (read : List Std.U8)
    (ps : List (Std.U64 × Slice Std.U8)) (hps : ∀ p ∈ ps, Part S p.1.val p.2.val) :
    ∀ st : State, Inv S st.1 st.2.1 st.2.2 read →
      placeAll st ps ⦃ r => st.1.val ≤ r.1.val ∧ Inv S r.1 r.2.1 r.2.2 read ⦄ := by
  induction ps with
  | nil => intro st hi; simp only [placeAll, WP.spec_ok]; exact ⟨le_refl _, hi⟩
  | cons p ps ih =>
    intro st hi
    simp only [placeAll]
    apply WP.spec_bind (place_spec S hS read st.1 st.2.1 st.2.2 p.1 p.2 hi
      (hps p (List.mem_cons_self ..)))
    rintro st' ⟨h1, h2⟩
    apply WP.spec_mono (ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) st' h2)
    rintro r ⟨r1, r2⟩
    exact ⟨by omega, r2⟩

/-- The empty receive state. -/
def empty : State := (0#u64, ⟨[], by simp⟩, alloc.vec.Vec.from [] (by simp))

/-- For any order, repetition and overlap of parts cut from one stream `S`, the octets handed to
the reader are the first `delivered` octets of `S`, each once and in order; the held parts never
pass `HELD_MAX` and the inbox never passes `INBOX_MAX`. -/
theorem received_prefix (S : List Std.U8) (hS : S.length ≤ Std.U64.max)
    (ps : List (Std.U64 × Slice Std.U8)) (hps : ∀ p ∈ ps, Part S p.1.val p.2.val) :
    placeAll empty ps ⦃ r =>
      r.2.1.val = S.take r.1.val ∧ r.1.val ≤ S.length ∧ r.2.2.val.length ≤ 64 ∧
      r.2.1.val.length ≤ 1048576 ⦄ := by
  apply WP.spec_mono (placeAll_spec S hS [] ps hps empty
    ⟨by simp [empty], by simp [empty], by simp [empty, HeldOk], by simp [empty],
      by simp [empty]⟩)
  rintro r ⟨_, hi⟩
  exact ⟨by simpa using hi.stream, hi.bound, hi.held_le, hi.inbox_le⟩

/-- `delivered` never falls: each `place` leaves it at or above where it was. -/
theorem delivered_monotone (S : List Std.U8) (hS : S.length ≤ Std.U64.max) (read : List Std.U8)
    (st : State) (hi : Inv S st.1 st.2.1 st.2.2 read) (offset : Std.U64) (data : Slice Std.U8)
    (hp : Part S offset.val data.val) :
    tunnel.receive.place st.1 st.2.1 st.2.2 offset data ⦃ r => st.1.val ≤ r.1.val ⦄ :=
  WP.spec_mono (place_spec S hS read st.1 st.2.1 st.2.2 offset data hi hp) (fun _ h => h.1)

end AnonRpcNox.Receive
