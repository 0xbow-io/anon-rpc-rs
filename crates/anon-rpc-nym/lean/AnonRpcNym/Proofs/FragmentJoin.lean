/-
Reassembly, from Nym's fragment format: the pieces of one set, inserted in any order, give back
the framed message once the last one is in.
-/
import AnonRpcNym.Proofs.FragmentSplit
import AnonRpcNym.Proofs.Sphinx
import AnonRpcNym.Proofs.Lateness
open Aeneas Aeneas.Std Result

namespace AnonRpcNym.FragmentJoin
open anon_rpc_nym AnonRpcNym.Proofs AnonRpcNym.Fragment AnonRpcNym.FragmentSplit

theorem list_contains_u32 (x : Std.U32) (l : List Std.U32) :
    listContains core.cmp.PartialEqU32 x l = ok (decide (x ∈ l)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listContains, core.cmp.PartialEqU32, core.cmp.impls.PartialEqU32.eq, Std.bind_ok]
    by_cases h : a = x
    · subst h; simp
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      congr 1
      simp only [decide_eq_decide]
      exact ⟨Or.inr, fun h' => h'.resolve_left (Ne.symm h)⟩

theorem header_set (set : Nat) (h : set < 2 ^ 31) :
    (set ||| 2 ^ 31) = 2 ^ 31 + set := by
  rw [Nat.lor_comm]; exact AnonRpcNym.Lateness.or_pow31 set h

theorem take4 {α : Type} (l : List α) (h : 4 ≤ l.length) :
    l.take 4 = [l[0], l[1], l[2], l[3]] := by
  match l, h with
  | a :: b :: c :: d :: _, _ => rfl

theorem take3 {α : Type} (l : List α) (h : 3 ≤ l.length) :
    l.take 3 = [l[0], l[1], l[2]] := by
  match l, h with
  | a :: b :: c :: _, _ => rfl

@[step] theorem reader_array_spec (N : Std.Usize) (r : wire.Reader) (h : N.val ≤ r.rest.length) :
    wire.Reader.array N r ⦃ res rd => ∃ a : Array Std.U8 N, res = .Ok a ∧
      a.val = r.rest.val.take N.val ∧ rd.rest.val = r.rest.val.drop N.val ⦄ := by
  unfold wire.Reader.array core.slice.Slice.split_first_chunk
  rw [dif_pos h]
  simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

theorem parse_spec (content : Array Std.U8 1611#usize) (sid t p : Nat) (c : List Nat)
    (hset : 0 < sid ∧ sid < 2 ^ 31) (hp : 1 ≤ p ∧ p ≤ t ∧ t ≤ 32)
    (hc : content.val.map (·.val) = header sid t p ++ c) :
    fragment.parse content ⦃ r => ∃ pc : fragment.Piece, r = .Ok pc ∧ pc.set.val = sid ∧
      pc.total.val = t ∧ pc.position.val = p ∧ pc.bytes.val.map (·.val) = c ⦄ := by
  have hlen : content.val.length = 1611 := by simp
  have hv : ∀ i (hi : i < 1611), content.val[i].val = (header sid t p ++ c)[i]'(by
      rw [← hc, List.length_map]; omega) := by
    intro i hi; simp only [← hc, List.getElem_map]
  have hs := header_set sid hset.2
  have h32 : fragment.PIECES_MAX.val = 32 := by unfold fragment.PIECES_MAX; rfl
  have hX : (sid ||| 2 ^ 31) < 2 ^ 32 := by rw [hs]; omega
  have g := fun i hi => hv i hi
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega)
  have g3 := g 3 (by omega); have g4 := g 4 (by omega); have g5 := g 5 (by omega)
  have g6 := g 6 (by omega)
  simp only [header, List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2 g3 g4 g5 g6
  unfold fragment.parse wire.Reader.new
  step*
  have hsv : s.val = content.val := by rw [s_post, Array.val_to_slice]
  rw [r_post] at cf_post; simp only at cf_post
  have e1 := core.ops.control_flow.ControlFlow.Continue.inj (cf_post.symm.trans ‹cf = _›)
  subst e1
  rw [r1_post] at cf1_post; simp only at cf1_post
  have e2 := core.ops.control_flow.ControlFlow.Continue.inj (cf1_post.symm.trans ‹cf1 = _›)
  subst e2
  have hset4 : set.val = (core.num.U32.from_be_bytes (Array.make 4#usize
      [content.val[0], content.val[1], content.val[2], content.val[3]] (by simp))).val := by
    show set.bv.toNat = (BitVec.cast (by simp) (BitVec.fromBEBytes _)).toNat
    rw [set_post, BitVec.toNat_cast, BitVec.toNat_cast, r_post1, hsv, take4 _ (by omega)]
    rfl
  have hsetv : set.val = 2 ^ 31 + sid := by
    rw [hset4, u32_from_be_val, g0, g1, g2, g3, ← hs]
    omega
  have ha3 : a.val = [content.val[4], content.val[5], content.val[6]] := by
    rw [r1_post1, r_post2, hsv, take3 _ (by simp only [List.length_drop]; omega)]
    simp only [List.getElem_drop]
  have htot : total.val = t := by simp only [total_post, ha3, List.getElem_cons_zero]; exact g4
  have hpos : position.val = p := by
    simp only [position_post, ha3, List.getElem_cons_zero, List.getElem_cons_succ]; exact g5
  have hlink : link = 0#u8 := by
    apply UScalar.eq_of_val_eq
    simp only [link_post, ha3, List.getElem_cons_zero, List.getElem_cons_succ]; exact g6
  have hi1 : i1 ≠ 0#u32 := by
    intro h0
    have : i1.val = 0 := by rw [h0]; rfl
    rw [i1_post, UScalar.val_and, hsetv, i_post, AnonRpcNym.Lateness.and_pow31] at this
    omega
  have hne : set ≠ i := by
    intro h0
    have : set.val = i.val := by rw [h0]
    omega
  have hp0 : position ≠ 0#u8 := by
    intro h0
    have : position.val = 0 := by rw [h0]; rfl
    omega
  have hpt : ¬ position > total := by
    rw [gt_iff_lt, UScalar.lt_equiv]; omega
  have htm : ¬ total > fragment.PIECES_MAX := by
    rw [gt_iff_lt, UScalar.lt_equiv, h32]; omega
  simp only [bne_iff_ne, ne_eq, hi1, hne, hlink, not_false_eq_true, ↓reduceIte, decide_true,
    Std.bind_ok, hp0, hpt, htm]
  step*
  simp only [wire.Reader.impl.rest, Std.bind_ok, WP.spec_ok]
  refine ⟨_, rfl, ?_, htot, hpos, ?_⟩
  · have hn : (~~~i).val = 2 ^ 32 - 1 - i.val := by
      show (~~~i.bv).toNat = _
      rw [BitVec.toNat_not]; rfl
    rw [i3_post, UScalar.val_and, i2_post, hn, hsetv, i_post, show (2 : Nat) ^ 32 - 1 - 2 ^ 31 = 2 ^ 31 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rw [r1_post2, r_post2, hsv, List.drop_drop, List.map_drop, hc]
    simp [header]

/-- What a set holds once the positions in `S` (from 0) are in: their chunks of the framed message,
zeros elsewhere. -/
def held (m : List Nat) (t : Nat) (S : List Nat) : List Nat :=
  (List.range (t * 1604)).map fun j => if j / 1604 ∈ S then (framed m t).getD j 0 else 0

/-- A reassembly set for set id `sid` of `t` pieces with positions `S` in. -/
structure Holds (sid : Nat) (m : List Nat) (t : Nat) (S : List Nat) (st : fragment.Set) : Prop where
  id : st.id.val = sid
  total : st.total.val = t
  seen : ∀ k, st.seen.val.testBit k = decide (k ∈ S)
  bytes : st.bytes.val.map (·.val) = held m t S

theorem held_length (m : List Nat) (t : Nat) (S : List Nat) : (held m t S).length = t * 1604 := by
  simp [held]

theorem held_nil (m : List Nat) (t : Nat) : held m t [] = List.replicate (t * 1604) 0 := by
  simp [held, List.map_const']

theorem held_full (m : List Nat) (t : Nat) (S : List Nat) (hm : m.length + 1 ≤ t * 1604)
    (hS : ∀ k < t, k ∈ S) : held m t S = framed m t := by
  apply List.ext_getElem (by rw [held_length, framed_length m t hm])
  intro j h1 h2
  rw [held_length] at h1
  simp only [held, List.getElem_map, List.getElem_range]
  rw [if_pos (hS _ (Nat.div_lt_of_lt_mul (by omega))), List.getD_eq_getElem _ _ h2]

theorem held_insert (m : List Nat) (t : Nat) (S : List Nat) (i : Nat) (hm : m.length + 1 ≤ t * 1604)
    (hi : i < t) :
    held m t (i :: S) = (held m t S).take (i * 1604) ++ chunk m t i ++
      (held m t S).drop (i * 1604 + 1604) := by
  have hf := framed_length m t hm
  have hit : i * 1604 + 1604 ≤ t * 1604 := by
    have := Nat.mul_le_mul_right 1604 (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; exact this
  have hcl : (chunk m t i).length = 1604 := by simp only [chunk, List.length_take, List.length_drop, hf]; omega
  have hA : ((held m t S).take (i * 1604)).length = i * 1604 := by
    rw [List.length_take, held_length]; exact Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) hit)
  have hB : ((held m t S).take (i * 1604) ++ chunk m t i).length = i * 1604 + 1604 := by
    rw [List.length_append, hA, hcl]
  have hC : ((held m t S).drop (i * 1604 + 1604)).length = t * 1604 - (i * 1604 + 1604) := by
    rw [List.length_drop, held_length]
  apply List.ext_getElem
  · rw [List.length_append, hB, hC, held_length]; omega
  intro j h1 h2
  rw [held_length] at h1
  by_cases hb : j < i * 1604 + 1604
  · rw [List.getElem_append_left (by rw [hB]; exact hb)]
    by_cases ha : j < i * 1604
    · rw [List.getElem_append_left (by rw [hA]; exact ha), List.getElem_take]
      simp only [held, List.getElem_map, List.getElem_range, List.mem_cons]
      have : j / 1604 ≠ i := by
        have := (Nat.div_lt_iff_lt_mul (by omega)).mpr ha; omega
      simp only [this, false_or]
    · have hj : j / 1604 = i := by omega
      have hle : (List.take (i * 1604) (held m t S)).length ≤ j := by
        rw [hA]; exact Nat.le_of_not_lt ha
      rw [List.getElem_append_right hle]
      simp only [hA]
      simp only [held, List.getElem_map, List.getElem_range, List.mem_cons, hj, true_or,
        ↓reduceIte, chunk, List.getElem_take, List.getElem_drop]
      have e : i * 1604 + (j - i * 1604) = j := Nat.add_sub_cancel' (Nat.le_of_not_lt ha)
      simp only [e]
      rw [List.getD_eq_getElem _ _ (by omega)]
  · have hle : ((held m t S).take (i * 1604) ++ chunk m t i).length ≤ j := by
      rw [hB]; exact Nat.le_of_not_lt hb
    rw [List.getElem_append_right hle, List.getElem_drop]
    simp only [hB]
    simp only [held, List.getElem_map, List.getElem_range, List.mem_cons]
    have : j / 1604 ≠ i := by omega
    have e : i * 1604 + 1604 + (j - (i * 1604 + 1604)) = j := Nat.add_sub_cancel' (Nat.le_of_not_lt hb)
    simp only [e, this, false_or]

theorem count_mem (L : List Nat) (n : Nat) (hn : L.Nodup) (hs : ∀ x ∈ L, x < n) :
    (List.range n).countP (fun k => decide (k ∈ L)) = L.length := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) hn).mpr
  intro x
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hs x h, h⟩⟩

theorem index_of_new (R : fragment.Reassembly) (id : Std.U32) (total : Std.U8) (now : Std.U64)
    (h : R.sets.val = []) :
    R.index_of id total now ⦃ i R' => i.val = 0 ∧ R'.finished = R.finished ∧
      ∃ v : alloc.vec.Vec Std.U8, R'.sets.val =
        [{ id, total, seen := 0#u32, touched_nanos := now, bytes := v }] ∧
        v.val = List.replicate (total.val * 1604) 0#u8 ⦄ := by
  unfold fragment.Reassembly.index_of fragment.Reassembly.index_of_loop
  apply WP.spec_bind (loop.spec_decr_nat (fun _ => 0) (fun i : Std.Usize => i.val = 0)
    (fun (r : Std.Usize × alloc.vec.Vec fragment.Set ×
        alloc.collections.vec_deque.VecDeque Std.U32 alloc.alloc.Global) =>
      r.1.val = 0 ∧ r.2.2 = R.finished ∧ ∃ v : alloc.vec.Vec Std.U8, r.2.1.val =
        [{ id, total, seen := 0#u32, touched_nanos := now, bytes := v }] ∧
        v.val = List.replicate (total.val * 1604) 0#u8) _ _ ?_ rfl)
  · rintro ⟨i, v, vd⟩ ⟨h1, h2, h3⟩
    step*
  · intro i hi
    unfold fragment.Reassembly.index_of_loop.body
    have hs : (alloc.vec.Vec.deref R.sets).length ≤ i.val := by
      simp [alloc.vec.Vec.deref, Slice.length, h]
    apply WP.spec_bind (slice_get_none_spec _ _ hs)
    rintro o rfl
    have hl : alloc.vec.Vec.len R.sets ≠ fragment.SETS_MAX := by
      intro e
      have : (alloc.vec.Vec.len R.sets).val = 64 := by rw [e]; unfold fragment.SETS_MAX; rfl
      rw [alloc.vec.Vec.len_val] at this
      simp [alloc.vec.Vec.length, h] at this
    simp only [if_neg hl, Std.bind_ok, lift]
    have e1 := core.convert.num.FromUsizeU8.from_val_eq total
    step
    step
    step
    step with alloc.vec.Vec.push_spec
    step*
    done

theorem index_of_found (R : fragment.Reassembly) (id : Std.U32) (total : Std.U8) (now : Std.U64)
    (st : fragment.Set) (h : R.sets.val = [st]) (hid : st.id = id) :
    R.index_of id total now ⦃ i R' => i.val = 0 ∧ R' = R ⦄ := by
  unfold fragment.Reassembly.index_of fragment.Reassembly.index_of_loop
  apply WP.spec_bind (loop.spec_decr_nat (fun _ => 0) (fun i : Std.Usize => i.val = 0)
    (fun (r : Std.Usize × alloc.vec.Vec fragment.Set ×
        alloc.collections.vec_deque.VecDeque Std.U32 alloc.alloc.Global) =>
      r.1.val = 0 ∧ r.2.1 = R.sets ∧ r.2.2 = R.finished) _ _ ?_ rfl)
  · rintro ⟨i, v, vd⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h2 h3
    step*
  · intro i hi
    unfold fragment.Reassembly.index_of_loop.body
    have hs : i.val < (alloc.vec.Vec.deref R.sets).length := by
      simp [alloc.vec.Vec.deref, Slice.length, h, hi]
    apply WP.spec_bind (slice_get_spec _ _ hs)
    rintro o rfl
    have hd : (alloc.vec.Vec.deref R.sets).val = [st] := by simp [alloc.vec.Vec.deref, h]
    have hg : ∀ h0, (alloc.vec.Vec.deref R.sets).val[0]'h0 = st := by
      intro h0; rw [List.getElem_of_eq hd]; simp
    simp only [hi, hg, hid, ↓reduceIte]
    simp [hi]

/-- The finished queue's ids, front first. -/
def dq (q : alloc.collections.vec_deque.VecDeque Std.U32 alloc.alloc.Global) : List Std.U32 := q.val

theorem pop_front_spec (q : alloc.collections.vec_deque.VecDeque Std.U32 alloc.alloc.Global) :
    alloc.collections.vec_deque.VecDeque.pop_front q ⦃ _ q' => dq q' = (dq q).tail ⦄ := by
  unfold alloc.collections.vec_deque.VecDeque.pop_front
  exact (WP.spec_ok _).mpr rfl

theorem push_back_spec (q : alloc.collections.vec_deque.VecDeque Std.U32 alloc.alloc.Global)
    (x : Std.U32) (h : (dq q).length + 1 ≤ Std.Usize.max) :
    alloc.collections.vec_deque.VecDeque.push_back q x ⦃ _ => True ⦄ := by
  unfold alloc.collections.vec_deque.VecDeque.push_back
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i hc; exact absurd h hc

theorem finish_true (R : fragment.Reassembly) (x : Std.U32) (h : (dq R.finished).length ≤ 256) :
    R.finish x ⦃ _ => True ⦄ := by
  have hmax : 257 ≤ Std.Usize.max := by scalar_tac
  unfold fragment.Reassembly.finish alloc.collections.vec_deque.VecDeque.len
  simp only [Std.bind_ok]
  split
  · have hp : (do
        let (_, vd1) ← alloc.collections.vec_deque.VecDeque.pop_front R.finished
        ok vd1) ⦃ vd => dq vd = (dq R.finished).tail ⦄ :=
      WP.spec_bind (pop_front_spec R.finished) (fun r hr => by
        obtain ⟨o, q'⟩ := r
        exact (WP.spec_ok _).mpr hr)
    apply WP.spec_bind hp
    intro q' hq'
    apply WP.spec_bind (push_back_spec q' x (by rw [hq', List.length_tail]; omega))
    intro _ _
    exact (WP.spec_ok _).mpr trivial
  · apply WP.spec_bind ((WP.spec_ok R.finished).mpr rfl : (ok R.finished) ⦃ vd => vd = R.finished ⦄)
    intro vd hvd
    subst hvd
    apply WP.spec_bind (push_back_spec R.finished x (by omega))
    intro _ _
    exact (WP.spec_ok _).mpr trivial

/-- What one insert gives: `none` and the set with position `i` added while pieces are missing,
the framed message once the last one is in. -/
def Inserted (sid : Nat) (m : List Nat) (t : Nat) (S : List Nat) (R : fragment.Reassembly)
    (r : core.result.Result (Option (alloc.vec.Vec Std.U8)) fragment.Dropped)
    (R' : fragment.Reassembly) : Prop :=
  if S.length < t then r = .Ok none ∧ R'.finished = R.finished ∧
    ∃ st, R'.sets.val = [st] ∧ Holds sid m t S st
  else ∃ v : alloc.vec.Vec Std.U8, r = .Ok (some v) ∧ v.val.map (·.val) = framed m t

theorem insert_spec (R : fragment.Reassembly) (content : Array Std.U8 1611#usize) (now : Std.U64)
    (sid t : Nat) (m : List Nat) (S : List Nat) (q : Nat)
    (hset : 0 < sid ∧ sid < 2 ^ 31) (ht : t ≤ 32) (hm : m.length + 1 ≤ t * 1604)
    (hi : q < t) (hiS : q ∉ S) (hS : ∀ k ∈ S, k < t) (hnd : S.Nodup)
    (hfin : ∀ x ∈ R.finished.val, x.val ≠ sid) (hfl : (dq R.finished).length ≤ 256)
    (hR : (S = [] ∧ R.sets.val = []) ∨ ∃ st, R.sets.val = [st] ∧ Holds sid m t S st)
    (hc : content.val.map (·.val) = header sid t (q + 1) ++ chunk m t q) :
    R.insert content now ⦃ r R' => Inserted sid m t (q :: S) R r R' ⦄ := by
  unfold fragment.Reassembly.insert
  obtain ⟨r, hr, pc, rfl, hps, hpt, hpp, hpb⟩ :=
    exists_of_spec (parse_spec content sid t (q + 1) (chunk m t q) hset ⟨by omega, by omega, ht⟩ hc)
  simp only [hr, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hcont : alloc.collections.vec_deque.VecDeque.contains core.cmp.PartialEqU32 R.finished
      pc.set = ok false := by
    simp only [alloc.collections.vec_deque.VecDeque.contains, list_contains_u32]
    congr 1
    exact decide_eq_false (fun hx => hfin _ hx hps)
  simp only [hcont, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  have hidx : R.index_of pc.set pc.total now ⦃ j R1 => j.val = 0 ∧ R1.finished = R.finished ∧
      ∃ st1, R1.sets.val = [st1] ∧ Holds sid m t S st1 ⦄ := by
    rcases hR with ⟨rfl, h0⟩ | ⟨st, h1, hH⟩
    · apply WP.spec_mono (index_of_new R _ _ now h0)
      rintro ⟨j, R1⟩ ⟨a, b, v, c, d⟩
      refine ⟨a, b, _, c, ⟨hps, hpt, ?_, ?_⟩⟩
      · intro k; simp
      · rw [d, held_nil, hpt]; simp [List.map_replicate]
    · apply WP.spec_mono (index_of_found R _ _ now st h1
        (UScalar.eq_of_val_eq (hH.id.trans hps.symm)))
      rintro ⟨j, R1⟩ ⟨a, rfl⟩
      exact ⟨a, rfl, st, h1, hH⟩
  obtain ⟨⟨idx, R1⟩, hx, hidx0, hfin1, st1, hs1, hH1⟩ := exists_of_spec hidx
  simp only [hx, Std.bind_ok]
  have hlen1 : (alloc.vec.Vec.deref_mut R1.sets).1.length = 1 := by
    show R1.sets.val.length = 1
    rw [hs1]; rfl
  simp only [lift, Std.bind_ok, alloc.vec.Vec.deref_mut]
  have hsv : R1.sets.slice.val = [st1] := hs1
  apply WP.spec_bind (slice_get_mut_spec _ idx (by
    rw [hidx0]; show 0 < R1.sets.slice.val.length; rw [hsv]; simp))
  rintro ⟨o, back⟩ ⟨ho, hback⟩
  have hg : R1.sets.slice.val[idx.val]'(by
      rw [hidx0]; show 0 < R1.sets.slice.val.length; rw [hsv]; simp) = st1 := by
    rw [List.getElem_of_eq hsv]; simp [hidx0]
  rw [hg] at ho
  subst ho
  have htot : st1.total = pc.total := UScalar.eq_of_val_eq (hH1.total.trans hpt.symm)
  simp only [htot, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hf := framed_length m t hm
  have hbl : st1.bytes.slice.length = t * 1604 := by
    have := congrArg List.length hH1.bytes
    rw [List.length_map, held_length] at this; exact this
  have hpbl : pc.bytes.length = 1604 := by
    have := congrArg List.length hpb
    rw [List.length_map] at this
    rw [show pc.bytes.length = pc.bytes.val.length from rfl, this]
    simp only [chunk, List.length_take, List.length_drop, hf]; omega
  have hqt : q * 1604 + 1604 ≤ t * 1604 := by
    have := Nat.mul_le_mul_right 1604 (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; exact this
  have hsz : U32.size = 2 ^ 32 := by rw [U32.size_def, U32.numBits_def]; rfl
  step*
  all_goals (have hb : bit.val = 2 ^ q := (by
    rw [bit_post, i_post, hpp, Nat.add_sub_cancel, Nat.one_shiftLeft, hsz]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) (show q < 32 by omega))))
  · exfalso
    rename_i hdup
    have hz : st1.seen &&& bit = 0#u32 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, hb, show (0#u32 : Std.U32).val = 0 from rfl]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, hH1.seen]
      by_cases hj : q = j
      · subst hj; simp [hiS]
      · simp [hj]
    rw [hz] at hdup
    simp at hdup
  · subst slot2_post
    have hseen : ∀ k, (st1.seen ||| bit).val.testBit k = decide (k ∈ q :: S) := by
      intro k
      rw [UScalar.val_or, hb, Nat.testBit_or, hH1.seen, Nat.testBit_two_pow]
      by_cases hk : q = k
      · subst hk; simp
      · simp [hk, eq_comm]
    have hnd' : (q :: S).Nodup := List.nodup_cons.mpr ⟨hiS, hnd⟩
    have hlt : ∀ k ∈ q :: S, k < 32 := by
      intro k hk; rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · have := hS k hk; omega
    have hcount : core.num.U32.count_ones (st1.seen ||| bit) =
        ok ⟨BitVec.ofNat 32 (q :: S).length⟩ := by
      simp only [core.num.U32.count_ones]
      congr 3
      rw [← count_mem (q :: S) 32 hnd' hlt]
      congr 1; funext k; exact hseen k
    have hSl : (q :: S).length ≤ t := by
      have := List.Nodup.subperm hnd' (l₂ := List.range t) (fun k hk => by
        rcases List.mem_cons.mp hk with rfl | hk
        · exact List.mem_range.mpr hi
        · exact List.mem_range.mpr (hS k hk))
      simpa using this.length_le
    have hbytes : (split_at_mut_back (s2, split_at_mut_back1 (pc.bytes, s3))).val.map (·.val) =
        held m t (q :: S) := by
      have hat : «at».val = q * 1604 := by
        rw [at_post, core.convert.num.FromUsizeU8.from_val_eq, i_post, hpp, i4_post, Nat.add_sub_cancel]
      obtain ⟨e1, l1⟩ := slot1_post4 pc.bytes s3 (by rw [hpbl, i4_post]) slot1_post1
      obtain ⟨e2, -⟩ := s2_post4 s2 _ s2_post (by rw [l1, s2_post1])
      rw [e2, e1, List.map_append, List.map_append, s2_post2, slot1_post3, s2_post3, hpb,
        List.map_take, List.map_drop, List.map_drop, List.drop_drop,
        show st1.bytes.slice.val.map (·.val) = held m t S from hH1.bytes, hat, i4_post,
        held_insert m t S q hm hi, List.append_assoc]
    rw [hcount]
    simp only [Std.bind_ok]
    have hcmp : (⟨BitVec.ofNat 32 (q :: S).length⟩ : Std.U32) <
        core.convert.num.FromU32U8.from st1.total ↔ (q :: S).length < t := by
      rw [UScalar.lt_equiv, core.convert.num.FromU32U8.from_val_eq, hH1.total]
      show (BitVec.ofNat 32 (q :: S).length).toNat < t ↔ _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hH2 : Holds sid m t (q :: S)
        { id := st1.id
          total := st1.total
          seen := st1.seen ||| bit
          touched_nanos := now
          bytes := { slice := split_at_mut_back (s2, split_at_mut_back1 (pc.bytes, s3)) } } :=
      ⟨hH1.id, hH1.total, hseen, hbytes⟩
    by_cases hlt' : (q :: S).length < t
    · rw [if_pos (hcmp.mpr hlt')]
      simp only [WP.spec_ok, Inserted, if_pos hlt']
      refine ⟨rfl, hfin1, _, ?_, hH2⟩
      show (back _).val = _
      rw [hback, Slice.set_opt_val_eq, set_opt_some, hsv, hidx0]
      rfl
    · rw [if_neg (fun h => hlt' (hcmp.mp h))]
      have hv : ∀ x : fragment.Set, (back (some x)).val = [x] := by
        intro x; rw [hback, Slice.set_opt_val_eq, set_opt_some, hsv, hidx0]; rfl
      simp only [alloc.vec.Vec.swap_remove]
      generalize hst : ({ id := st1.id
                          total := st1.total
                          seen := st1.seen ||| bit
                          touched_nanos := now
                          bytes := { slice := split_at_mut_back (s2, split_at_mut_back1 (pc.bytes, s3)) } } :
        fragment.Set) = st' at hH2
      have hl0 : idx.val < ({ slice := back (some st') } : alloc.vec.Vec fragment.Set).length := by
        show idx.val < (back (some st')).val.length
        rw [hv, hidx0]; simp
      have hel : ∀ h, (alloc.vec.Vec.val { slice := back (some st') })[idx.val]'h = st' := by
        intro h; simp only [alloc.vec.Vec.val]; rw [List.getElem_of_eq (hv st')]; simp [hidx0]
      simp only [hl0, ↓reduceDIte, Std.bind_ok, hel]
      apply WP.spec_bind (finish_true _ _ (by rw [hfin1]; exact hfl))
      intro R2 _
      simp only [WP.spec_ok, Inserted, if_neg hlt']
      refine ⟨_, rfl, ?_⟩
      have hall : ∀ k < t, k ∈ q :: S := by
        intro k hk
        by_contra hn
        have hsub := List.Nodup.subperm hnd' (l₂ := (List.range t).erase k) (fun x hx => by
          rw [List.mem_erase_of_ne (by rintro rfl; exact hn hx), List.mem_range]
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hi
          · exact hS x hx)
        have := hsub.length_le
        rw [List.length_erase_of_mem (List.mem_range.mpr hk), List.length_range] at this
        omega
      rw [show st'.bytes.val.map (·.val) = held m t (q :: S) from hH2.bytes, held_full m t _ hm hall]

/-- Inserting the contents in turn, each at its time, collecting what each insert gives. -/
def run (R : fragment.Reassembly) : List (Array Std.U8 1611#usize × Std.U64) →
    Result (List (core.result.Result (Option (alloc.vec.Vec Std.U8)) fragment.Dropped))
  | [] => ok []
  | (c, n) :: rest => do
    let (r, R') ← R.insert c n
    let rs ← run R' rest
    ok (r :: rs)

theorem run_spec (sid t : Nat) (m : List Nat) (contents : Nat → Array Std.U8 1611#usize)
    (hset : 0 < sid ∧ sid < 2 ^ 31) (ht : t ≤ 32) (hm : m.length + 1 ≤ t * 1604)
    (hc : ∀ i < t, (contents i).val.map (·.val) = header sid t (i + 1) ++ chunk m t i)
    (o : List Nat) :
    ∀ (S : List Nat) (R : fragment.Reassembly) (nows : List Std.U64),
      o ≠ [] → (S ++ o).Nodup → (∀ k ∈ S ++ o, k < t) → S.length + o.length = t →
      nows.length = o.length →
      (∀ x ∈ R.finished.val, x.val ≠ sid) → (dq R.finished).length ≤ 256 →
      ((S = [] ∧ R.sets.val = []) ∨ ∃ st, R.sets.val = [st] ∧ Holds sid m t S st) →
      run R ((o.map contents).zip nows) ⦃ rs => ∃ v : alloc.vec.Vec Std.U8,
        rs = List.replicate (o.length - 1) (.Ok none) ++ [.Ok (some v)] ∧
        v.val.map (·.val) = framed m t ⦄ := by
  induction o with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons q o ih =>
    intro S R nows _ hnd hlt hlen hnl hfin hfl hR
    obtain ⟨n, ns, rfl⟩ : ∃ n ns, nows = n :: ns := by
      cases nows with
      | nil => simp at hnl
      | cons n ns => exact ⟨n, ns, rfl⟩
    have hqS : q ∉ S := fun h => by
      have := (List.nodup_append.mp hnd).2.2 q h q (List.mem_cons_self ..); exact this rfl
    have hSn : S.Nodup := (List.nodup_append.mp hnd).1
    have hqt : q < t := hlt q (List.mem_append_right _ (List.mem_cons_self ..))
    have hS : ∀ k ∈ S, k < t := fun k hk => hlt k (List.mem_append_left _ hk)
    simp only [List.map_cons, List.zip_cons_cons, run]
    apply WP.spec_bind (insert_spec R (contents q) n sid t m S q hset ht hm hqt hqS hS hSn hfin hfl hR
      (hc q hqt))
    rintro ⟨r, R'⟩ hins
    simp only [Inserted] at hins
    split at hins
    · rename_i hlt'
      obtain ⟨rfl, hfin', st, hst, hH⟩ := hins
      have ho : o ≠ [] := by
        rintro rfl; simp only [List.length_cons, List.length_nil] at hlen hlt'; omega
      have := ih (q :: S) R' ns ho
        (List.perm_middle.nodup_iff.mp hnd)
        (fun k hk => hlt k (List.perm_middle.mem_iff.mpr hk))
        (by simp only [List.length_cons] at hlen ⊢; omega)
        (by simp only [List.length_cons] at hnl; omega)
        (by rw [hfin']; exact hfin) (by rw [show dq R'.finished = dq R.finished from congrArg dq hfin']; exact hfl)
        (Or.inr ⟨st, hst, hH⟩)
      apply WP.spec_bind this
      rintro rs ⟨v, rfl, hv⟩
      refine (WP.spec_ok _).mpr ⟨v, ?_, hv⟩
      obtain ⟨k, hk⟩ : ∃ k, o.length = k + 1 := ⟨o.length - 1, by
        cases o with | nil => exact absurd rfl ho | cons _ _ => simp⟩
      simp [hk, List.replicate_succ]
    · rename_i hge
      obtain ⟨v, rfl, hv⟩ := hins
      have ho : o = [] := by
        simp only [List.length_cons] at hlen hge
        cases o with | nil => rfl | cons _ _ => simp at hlen; omega
      subst ho
      obtain rfl : ns = [] := by simpa using hnl
      simp only [List.map_nil, List.zip_nil_left, run, Std.bind_ok]
      exact (WP.spec_ok _).mpr ⟨v, by simp, hv⟩

/-- Reassembly in any order: a reassembly with no open set and no record of set `sid` that is
handed the pieces `split` makes of `message` (each the header of `sid`, `t` and its position, then
its chunk), in any order and at any times, answers `none` to all but the last and the framed
message to the last; `unpad` of that gives the message back. -/
theorem join_any_order (sid : Nat) (msg : Slice Std.U8) (hset : 0 < sid ∧ sid < 2 ^ 31)
    (hL : msg.length ≤ 51327) (contents : Nat → Array Std.U8 1611#usize)
    (hc : ∀ i < (msg.length + 1 + 1603) / 1604, (contents i).val.map (·.val) =
      header sid ((msg.length + 1 + 1603) / 1604) (i + 1) ++
        chunk (msg.val.map (·.val)) ((msg.length + 1 + 1603) / 1604) i)
    (order : List Nat) (hperm : order.Perm (List.range ((msg.length + 1 + 1603) / 1604)))
    (nows : List Std.U64) (hn : nows.length = order.length)
    (R : fragment.Reassembly) (hR : R.sets.val = []) (hfin : ∀ x ∈ R.finished.val, x.val ≠ sid)
    (hfl : (dq R.finished).length ≤ 256) :
    run R ((order.map contents).zip nows) ⦃ rs => ∃ v : alloc.vec.Vec Std.U8,
      rs = List.replicate (order.length - 1) (.Ok none) ++ [.Ok (some v)] ∧
      sphinx.unpad (alloc.vec.Vec.deref v) ⦃ r => ∃ s, r = some s ∧ s.val = msg.val ⦄ ⦄ := by
  have hml : msg.length = msg.val.length := rfl
  have ht : (msg.length + 1 + 1603) / 1604 ≤ 32 := by omega
  have hm : (msg.val.map (·.val)).length + 1 ≤ (msg.length + 1 + 1603) / 1604 * 1604 := by
    rw [List.length_map, ← hml]; omega
  have hol : order.length = (msg.length + 1 + 1603) / 1604 := by rw [hperm.length_eq, List.length_range]
  have hne : order ≠ [] := by rintro rfl; simp at hol; omega
  apply WP.spec_mono (run_spec sid _ _ contents hset ht hm hc order [] R nows hne
    (by simpa using hperm.nodup_iff.mpr List.nodup_range)
    (fun k hk => by simp only [List.nil_append] at hk; exact List.mem_range.mp (hperm.mem_iff.mp hk))
    (by simp [hol]) hn hfin hfl (Or.inl ⟨rfl, hR⟩))
  rintro rs ⟨v, hrs, hv⟩
  refine ⟨v, hrs, ?_⟩
  apply AnonRpcNym.Sphinx.unpad_spec _ msg.val ((msg.length + 1 + 1603) / 1604 * 1604 - msg.val.length - 1)
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]]
  apply List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h)
  rw [hv]
  simp [framed, List.map_replicate]

