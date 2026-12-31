/-
Fragmenting, from Nym's fragment format: the message, a 1 octet and zero padding make whole
1,604-octet chunks; piece `p` of `t` carries the set id with its top bit set, big-endian, then
`t`, `p` and a 0 link octet, then chunk `p`.
-/
import AnonRpcNym.Proofs.Fragment
import AnonRpcNym.Proofs.SphinxHeader
open Aeneas Aeneas.Std Result

namespace AnonRpcNym.FragmentSplit
open anon_rpc_nym AnonRpcNym.Proofs AnonRpcNym.Fragment AnonRpcNym.Address AnonRpcNym.SphinxHeader

/-- The message, its 1 marker and the zero padding to whole chunks. -/
def framed (m : List Nat) (t : Nat) : List Nat := m ++ 1 :: List.replicate (t * 1604 - m.length - 1) 0

/-- Chunk `i` (from 0) of the framed message. -/
def chunk (m : List Nat) (t i : Nat) : List Nat := ((framed m t).drop (i * 1604)).take 1604

/-- The 7-octet piece header. -/
def header (set t p : Nat) : List Nat :=
  let s := set ||| 2 ^ 31
  [s / 2 ^ 24 % 256, s / 2 ^ 16 % 256, s / 2 ^ 8 % 256, s % 256, t, p, 0]

/-- The pieces `split` should hand over, in order: each a position and its content. -/
def expected (set : Nat) (m : List Nat) (t : Nat) : List (Nat × List Nat) :=
  (List.range t).map fun i => (i + 1, header set t (i + 1) ++ chunk m t i)

/-- A callback that accepts exactly the expected pieces, in order, and panics on anything else. -/
def checker (set : Std.U32) :
    core.ops.function.FnMut (List (Nat × List Nat)) (fragment.FragmentId × Array Std.U8 1611#usize) Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut := fun st arg => match st with
    | [] => fail .panic
    | (p, c) :: rest =>
      if arg.1.set = set ∧ arg.1.position.val = p ∧ arg.2.val.map (·.val) = c then ok ((), rest)
      else fail .panic

@[step] theorem flag_spec : fragment.FLAG ⦃ f => f.val = 2 ^ 31 ⦄ := by
  unfold fragment.FLAG
  step*

theorem framed_length (m : List Nat) (t : Nat) (h : m.length + 1 ≤ t * 1604) :
    (framed m t).length = t * 1604 := by
  simp [framed]; omega

/-- Octet `j` of the framed message. -/
theorem framed_get (m : List Nat) (t j : Nat) (h : m.length + 1 ≤ t * 1604) (hj : j < t * 1604) :
    (framed m t)[j]'(by rw [framed_length m t h]; exact hj) =
      if hj' : j < m.length then m[j] else if j = m.length then 1 else 0 := by
  unfold framed
  by_cases h1 : j < m.length
  · rw [dif_pos h1, List.getElem_append_left h1]
  · rw [dif_neg h1, List.getElem_append_right (by omega)]
    by_cases h2 : j = m.length
    · subst h2; simp
    · rw [if_neg h2]
      obtain ⟨u, hu⟩ : ∃ u, j - m.length = u + 1 := ⟨j - m.length - 1, by omega⟩
      simp only [hu, List.getElem_cons_succ, List.getElem_replicate]

/-- Chunk `i` is the message's octets in it, then the marker when the message ends inside it,
then zeros. -/
theorem chunk_eq (m : List Nat) (t i : Nat) (h : m.length + 1 ≤ t * 1604) (hi : i < t) :
    chunk m t i = (m.drop (i * 1604)).take 1604 ++
      ((if i * 1604 ≤ m.length ∧ m.length < i * 1604 + 1604 then [1] else []) ++
      List.replicate (1604 - min (m.length - i * 1604) 1604 -
        (if i * 1604 ≤ m.length ∧ m.length < i * 1604 + 1604 then 1 else 0)) 0) := by
  have ht : i * 1604 + 1604 ≤ t * 1604 := by
    have : i + 1 ≤ t := hi
    calc i * 1604 + 1604 = (i + 1) * 1604 := by ring
      _ ≤ t * 1604 := Nat.mul_le_mul_right _ this
  apply List.ext_getElem
  · unfold chunk
    simp only [List.length_take, List.length_drop, framed_length m t h, List.length_append,
      List.length_replicate]
    split <;> simp <;> omega
  · intro j h1 h2
    unfold chunk at h1 ⊢
    have hj : j < 1604 := by simp only [List.length_take] at h1; omega
    simp only [List.getElem_take, List.getElem_drop]
    rw [framed_get m t _ h (by omega)]
    by_cases ha : i * 1604 + j < m.length
    · rw [dif_pos ha, List.getElem_append_left (by simp only [List.length_take, List.length_drop]; omega)]
      simp only [List.getElem_take, List.getElem_drop]
    · rw [dif_neg ha, List.getElem_append_right (by simp only [List.length_take, List.length_drop]; omega)]
      by_cases hb : i * 1604 + j = m.length
      · rw [if_pos hb]
        have hc1 : i * 1604 ≤ m.length := hb ▸ Nat.le_add_right _ _
        have hc2 : m.length < i * 1604 + 1604 := by rw [← hb]; exact Nat.add_lt_add_left hj _
        have hc : i * 1604 ≤ m.length ∧ m.length < i * 1604 + 1604 := ⟨hc1, hc2⟩
        simp only [if_pos hc, List.length_take, List.length_drop]
        have : j - min 1604 (m.length - i * 1604) = 0 := by
          rw [← hb, Nat.add_sub_cancel_left, Nat.min_eq_right hj.le, Nat.sub_self]
        simp only [this, List.singleton_append, List.getElem_cons_zero]
      · rw [if_neg hb]
        simp only [List.length_take, List.length_drop]
        split
        · rename_i hc
          obtain ⟨u, hu⟩ : ∃ u, j - min 1604 (m.length - i * 1604) = u + 1 :=
            ⟨j - min 1604 (m.length - i * 1604) - 1, by omega⟩
          simp only [hu, List.singleton_append, List.getElem_cons_succ, List.getElem_replicate]
        · simp only [List.nil_append, List.getElem_replicate]

theorem u32_be_list (x : Std.U32) :
    (core.num.U32.to_be_bytes x).val.map (·.val) =
      [x.val / 2 ^ 24 % 256, x.val / 2 ^ 16 % 256, x.val / 2 ^ 8 % 256, x.val % 256] := by
  have hl : (core.num.U32.to_be_bytes x).val.length = 4 := by simp
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.length_map] at h1
  rw [List.getElem_map, ← getElem!_pos _ i h1, u32_to_be_get x i (by omega)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> norm_num

/-- What the loop keeps: how far it has gone, what is left of the message, whether the marker is
written, and which pieces the callback still expects. -/
def Inv (set : Std.U32) (msg : Slice Std.U8) (t : Nat)
    (x : List (Nat × List Nat) × Slice Std.U8 × Bool × Std.U8) : Prop :=
  x.2.2.2.val ≤ t ∧ x.2.1.val = msg.val.drop (x.2.2.2.val * 1604) ∧
    (x.2.2.1 = true ↔ msg.length < x.2.2.2.val * 1604) ∧
    x.1 = (expected set.val (msg.val.map (·.val)) t).drop x.2.2.2.val

theorem split_loop_spec (set : Std.U32) (msg : Slice Std.U8) (t : Std.U8)
    (ht : msg.length + 1 ≤ t.val * 1604) (ht' : t.val * 1604 < msg.length + 1 + 1604)
    (x : List (Nat × List Nat) × Slice Std.U8 × Bool × Std.U8) (hx : Inv set msg t.val x) :
    fragment.split_loop (checker set) set x.1 t x.2.1 x.2.2.1 x.2.2.2
      ⦃ rest marked => rest.length = 0 ∧ marked = true ⦄ := by
  unfold fragment.split_loop
  apply loop.spec_decr_nat
    (fun (y : List (Nat × List Nat) × Slice Std.U8 × Bool × Std.U8) => t.val - y.2.2.2.val)
    (Inv set msg t.val)
  · rintro ⟨st, rest, marked, p⟩ ⟨hp, hrest, hmark, hst⟩
    simp only at hp hrest hmark hst
    have hml : msg.length = msg.val.length := rfl
    unfold fragment.split_loop.body wire.Writer.new
    dsimp only
    step*
    · simp only [wire.Writer.left, Std.bind_ok]
      have hL : rest.length = msg.length - p.val * 1604 := by
        show rest.val.length = _; rw [hrest]; simp
      have hpiece : piece.length = min (msg.length - p.val * 1604) 1604 := by
        rw [piece_post, i4_post, core.cmp.impls.OrdUsize.min_val, i3_post]
        simp only [Slice.len]; rw [← hL]; rfl
      have hw3 : writer3.rest.length = 1604 - piece.length := by
        rw [writer3_post2, writer2_post2, writer1_post2, s_post1, s1_post1, s2_post1]
      have hz3 : writer3.rest.val = List.replicate (1604 - piece.length) 0#u8 := by
        rw [writer3_post, writer2_post, writer1_post, s_post, Array.val_to_slice, Array.repeat_val,
          List.drop_drop, List.drop_drop, List.drop_replicate, s1_post1, s2_post1]
        congr 1
        show 1611 - _ = _
        omega
      have chain : ∀ S4 : Slice Std.U8, S4.length = writer3.rest.length →
          (to_slice_mut_back (put_back (put_back1 (put_back2 { rest := S4 }))).rest).val =
            s1.val ++ s2.val ++ piece.val ++ S4.val := by
        intro S4 hS4
        have e3 := writer3_post1 { rest := S4 } (by rw [← writer3_post2]; exact hS4)
        have e2 := writer2_post1 _ (by rw [e3.2, writer2_post2])
        have e1 := writer1_post1 _ (by rw [e2.2, writer1_post2])
        rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by
          rw [show (put_back (put_back1 (put_back2 { rest := S4 }))).rest.val.length =
            (put_back (put_back1 (put_back2 { rest := S4 }))).rest.length from rfl, e1.2]
          exact s_post1), e1.1, e2.1, e3.1]
        simp only [List.append_assoc]
      have hk : p.val < t.val := by scalar_tac
      have hcont : ∀ S4 : Slice Std.U8, S4.length = writer3.rest.length →
          S4.val.map (·.val) = (if p.val * 1604 ≤ msg.length ∧ msg.length < p.val * 1604 + 1604
            then [1] else []) ++ List.replicate (1604 - min (msg.length - p.val * 1604) 1604 -
            (if p.val * 1604 ≤ msg.length ∧ msg.length < p.val * 1604 + 1604 then 1 else 0)) 0 →
          (to_slice_mut_back (put_back (put_back1 (put_back2 { rest := S4 }))).rest).val.map (·.val) =
            header set.val t.val (p.val + 1) ++ chunk (msg.val.map (·.val)) t.val p.val := by
        intro S4 hl hv
        rw [chain S4 hl, List.map_append, List.map_append, List.map_append, hv,
          chunk_eq _ _ _ (by simp; omega) hk]
        have h1 : s1.val.map (·.val) = (header set.val t.val (p.val + 1)).take 4 := by
          rw [s1_post, Array.val_to_slice]
          have : a1.val = (core.num.U32.to_be_bytes i1).val := by
            rw [a1_post]; simp [core.num.U32.to_be_bytes, Array.from_val]
          rw [this, u32_be_list, i1_post, UScalar.val_or, i_post]
          rfl
        have h2 : s2.val.map (·.val) = [t.val, p.val + 1, 0] := by
          rw [s2_post, Array.val_to_slice]
          show [t.val, position1.val, (0#u8 : Std.U8).val] = _
          rw [position1_post]; rfl
        have h3 : piece.val.map (·.val) = ((msg.val.map (·.val)).drop (p.val * 1604)).take 1604 := by
          rw [piece_post2, i4_post, core.cmp.impls.OrdUsize.min_val, i3_post, Slice.len_val, hL,
            hrest, List.map_take, List.map_drop, ← List.take_take]
          apply List.take_of_length_le
          simp only [List.length_take, List.length_drop, List.length_map]
          omega
        rw [h1, h2, h3]
        simp only [header, List.take, List.cons_append, List.nil_append, List.length_map]
      have hafter : after.val = msg.val.drop (position1.val * 1604) := by
        rw [piece_post3, i4_post, core.cmp.impls.OrdUsize.min_val, i3_post, Slice.len_val, hL, hrest,
          List.drop_drop, position1_post]
        by_cases hge : 1604 ≤ msg.length - p.val * 1604
        · rw [Nat.min_eq_right hge, show p.val * 1604 + 1604 = (p.val + 1) * 1604 by ring]
        · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by rw [Nat.add_mul]; omega)]
      have hst' : st = (p.val + 1, header set.val t.val (p.val + 1) ++
          chunk (msg.val.map (·.val)) t.val p.val) ::
            (expected set.val (msg.val.map (·.val)) t.val).drop (p.val + 1) := by
        rw [hst, List.drop_eq_getElem_cons (by simp [expected]; exact hk)]
        simp [expected]
      have fin : ∀ (W : wire.Writer) (marked1 : Bool), W.rest.length = writer3.rest.length →
          W.rest.val.map (·.val) = (if p.val * 1604 ≤ msg.length ∧ msg.length < p.val * 1604 + 1604
            then [1] else []) ++ List.replicate (1604 - min (msg.length - p.val * 1604) 1604 -
            (if p.val * 1604 ≤ msg.length ∧ msg.length < p.val * 1604 + 1604 then 1 else 0)) 0 →
          (marked1 = true ↔ msg.length < (p.val + 1) * 1604) →
          ∃ st', (checker set).call_mut st ({ set := set, position := position1 },
              to_slice_mut_back (put_back (put_back1 (put_back2 W))).rest) = ok ((), st') ∧
            Inv set msg t.val (st', after, marked1, position1) ∧ t.val - position1.val < t.val - p.val := by
        intro W m1 hl hv hm
        have hc := hcont W.rest hl hv
        rw [show ({ rest := W.rest } : wire.Writer) = W from rfl] at hc
        rw [hst']
        simp only [checker]
        rw [if_pos (by simp only [position1_post, hc, and_self])]
        refine ⟨_, rfl, ?_, ?_⟩
        · simp only [Inv]
          exact ⟨by omega, hafter, by rw [hm, position1_post], by rw [position1_post]⟩
        · omega
      have hal : after.length = msg.length - p.val * 1604 - min (msg.length - p.val * 1604) 1604 := by
        rw [piece_post1, hL, i4_post, core.cmp.impls.OrdUsize.min_val, i3_post, Slice.len_val, hL]
      have hz3v : writer3.rest.val.map (·.val) = List.replicate (1604 - piece.length) 0 := by
        rw [hz3, List.map_replicate]; rfl
      have hk2 : (p.val + 1) * 1604 = p.val * 1604 + 1604 := by ring
      by_cases hb : b = true
      · have hb' : after.length = 0 := by rw [← b_post]; exact hb
        rw [if_pos hb]
        by_cases hleft : writer3.rest.len > 0#usize
        · have hleft' : 0 < writer3.rest.length := by
            have := hleft; rw [gt_iff_lt, UScalar.lt_equiv, Slice.len_val] at this; exact this
          rw [if_pos hleft]
          by_cases hm : marked = true
          · rw [if_pos hm]
            have hc : ¬(p.val * 1604 ≤ msg.length ∧ msg.length < p.val * 1604 + 1604) := by
              have := hmark.mp hm; omega
            obtain ⟨st', hcall, hinv, hdec⟩ := fin writer3 marked rfl
              (by rw [if_neg hc, if_neg hc, List.nil_append, hz3v, hpiece]; rfl)
              (by rw [hmark, hk2]; omega)
            simp only [show ({ rest := writer3.rest } : wire.Writer) = writer3 from rfl, hcall, Std.bind_ok]
            step*
            try exact ⟨hinv, hdec⟩
          · rw [if_neg hm]
            have hc : p.val * 1604 ≤ msg.length ∧ msg.length < p.val * 1604 + 1604 := by
              have := mt hmark.mpr hm; omega
            step as ⟨s4, hs4, hs4l⟩
            step as ⟨x, hx0, hx1, hx2⟩
            obtain ⟨w4, pb⟩ := x
            dsimp only at *
            have e := hx1 { rest := w4.rest } hx2
            have hv4 : w4.rest.val.map (·.val) = List.replicate (1604 - piece.length - 1) 0 := by
              rw [hx0, List.map_drop, hz3v, hs4l, List.drop_replicate]
            have hs4v : s4.val.map (·.val) = [1] := by rw [hs4]; rfl
            obtain ⟨st', hcall, hinv, hdec⟩ := fin { rest := (pb { rest := w4.rest }).rest } true e.2
              (by
                show (pb { rest := w4.rest }).rest.val.map (·.val) = _
                rw [e.1, if_pos hc, if_pos hc, List.map_append, hs4v, hv4, hpiece])
              (by simp only [true_iff]; omega)
            step*
            rw [hcall]
            step*
            try exact ⟨hinv, hdec⟩
        · have hleft' : writer3.rest.length = 0 := by
            have := hleft
            rw [gt_iff_lt, UScalar.lt_equiv, Slice.len_val] at this
            have h0 : (0#usize : Std.Usize).val = 0 := rfl
            omega
          rw [if_neg hleft]
          have hc : ¬(p.val * 1604 ≤ msg.length ∧ msg.length < p.val * 1604 + 1604) := by omega
          obtain ⟨st', hcall, hinv, hdec⟩ := fin { rest := writer3.rest } marked rfl
            (by rw [if_neg hc, if_neg hc, List.nil_append, hz3v, hpiece]; rfl)
            (by rw [hmark, hk2]; omega)
          step*
          rw [hcall]
          step*
          try exact ⟨hinv, hdec⟩
      · have hb' : after.length ≠ 0 := fun h => hb (by rw [b_post]; exact h)
        rw [if_neg hb]
        have hc : ¬(p.val * 1604 ≤ msg.length ∧ msg.length < p.val * 1604 + 1604) := by omega
        obtain ⟨st', hcall, hinv, hdec⟩ := fin { rest := writer3.rest } marked rfl
          (by rw [if_neg hc, if_neg hc, List.nil_append, hz3v, hpiece]; rfl)
          (by rw [hmark, hk2]; omega)
        step*
        rw [hcall]
        step*
        try exact ⟨hinv, hdec⟩
  · exact hx

/-- Splitting a message of at most 51327 octets hands the callback, in order, exactly the pieces
`expected` lists: piece `i` carries the header (set id with the fragment flag, total, position
`i + 1`, zero) and the `i`-th 1604-octet chunk of `message ++ [1] ++ zeros`. The returned total is
the one `pieces` gives. -/
theorem split_spec (set : Std.U32) (msg : Slice Std.U8) (h : msg.length ≤ 51327) :
    fragment.split (checker set) set msg
        (expected set.val (msg.val.map (·.val)) ((msg.length + 1 + 1603) / 1604))
      ⦃ r => ∃ t : Std.U8, r = .Ok t ∧ t.val = (msg.length + 1 + 1603) / 1604 ⦄ := by
  unfold fragment.split
  have hp : fragment.pieces (Slice.len msg) ⦃ r =>
      ∃ t : Std.U8, r = .Ok t ∧ t.val = (msg.length + 1 + 1603) / 1604 ⦄ :=
    WP.spec_mono (pieces_spec (Slice.len msg)) fun r hr => by
      rw [Slice.len_val, if_neg (by omega)] at hr; exact hr
  obtain ⟨r, hr, t, rfl, ht⟩ := exists_of_spec hp
  have hl := split_loop_spec set msg t (by omega) (by omega)
    (expected set.val (msg.val.map (·.val)) t.val, msg, false, 0#u8)
    ⟨by simp, by simp, by simp, by simp⟩
  rw [← ht]
  simp only [hr, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  apply WP.spec_bind hl
  rintro ⟨rest, marked⟩ ⟨hrest, hm⟩
  subst hm
  step*

/-- `padding_left` is the number of zeros `framed` puts after the marker. -/
theorem padding_left_framed (n : Std.Usize) (h : n.val ≤ 51327) :
    fragment.padding_left n ⦃ p => p.val = (n.val + 1 + 1603) / 1604 * 1604 - n.val - 1 ⦄ := by
  apply WP.spec_mono (padding_left_spec n h)
  intro p hp
  rw [hp]
  omega

end AnonRpcNym.FragmentSplit
