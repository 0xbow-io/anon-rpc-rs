/-
The portable Adler-32 (src/adler32.rs), proved on the extracted code: from any check whose two
sums are reduced, `portable` returns RFC 1950's check after the bytes, without a panic.
-/
import Inflate.Proofs.Kernels
open Aeneas Aeneas.Std Result ControlFlow

namespace inflate_decoder

/-- Lane `o` of a four-lane array, as a number. -/
abbrev lane4 (a : Std.Array Std.U32 4#usize) (o : Nat) : Nat := (a.val.getD o 0#u32).val

/-- Byte `o` of a group, as a number. -/
abbrev byte4 (g : Std.Array Std.U8 4#usize) (o : Nat) : Nat := (g.val.getD o 0#u8).val

theorem lane4_set (a : Std.Array Std.U32 4#usize) (i : Std.Usize) (x : Std.U32) (o : Nat)
    (hi : i.val < 4) : lane4 (a.set i x) o = if o = i.val then x.val else lane4 a o := by
  have hl : a.val.length = 4 := by simp
  simp only [lane4, Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : o = i.val
  · subst h; simp [hl, hi]
  · simp [Ne.symm h, h]

theorem lane4_eq (a : Std.Array Std.U32 4#usize) (o : Nat) (h : o < 4) :
    lane4 a o = (a.val[o]'(by simp; omega)).val := by
  simp [lane4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : o < a.val.length)]

theorem byte4_eq (g : Std.Array Std.U8 4#usize) (o : Nat) (h : o < 4) :
    byte4 g o = (g.val[o]'(by simp; omega)).val := by
  simp [byte4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : o < g.val.length)]

abbrev LaneState := Std.Array Std.U32 4#usize × Std.Array Std.U32 4#usize × Std.Usize

/-- What the lane loop leaves from `lane` on: each lane at or past `lane` has the group's byte
added, and its prefix the new lane value added; lanes before `lane` are as they were. -/
def LanesDone (g : Std.Array Std.U8 4#usize) (x : LaneState)
    (r : Std.Array Std.U32 4#usize × Std.Array Std.U32 4#usize) : Prop :=
  ∀ o < 4,
    (x.2.2.val ≤ o → lane4 r.1 o = lane4 x.1 o + byte4 g o ∧
      lane4 r.2 o = lane4 x.2.1 o + lane4 x.1 o + byte4 g o) ∧
    (o < x.2.2.val → lane4 r.1 o = lane4 x.1 o ∧ lane4 r.2 o = lane4 x.2.1 o)

/-- The lane loop adds group `g` lane by lane from `lane` on. -/
theorem lanes_spec (g : Std.Array Std.U8 4#usize) (lanes prefixes : Std.Array Std.U32 4#usize)
    (lane : Std.Usize) (hl : lane.val ≤ 4)
    (hfit : ∀ o < 4, lane.val ≤ o → lane4 prefixes o + lane4 lanes o + byte4 g o ≤ 4294967295) :
    adler32.run_sums_loop0_loop0 lanes prefixes g lane ⦃ r =>
      LanesDone g (lanes, prefixes, lane) r ⦄ := by
  unfold adler32.run_sums_loop0_loop0
  refine loop_run _ (fun x : LaneState => 4 - x.2.2.val)
    (fun x : LaneState => x.2.2.val ≤ 4 ∧
      ∀ o < 4, x.2.2.val ≤ o → lane4 x.2.1 o + lane4 x.1 o + byte4 g o ≤ 4294967295)
    (LanesDone g) ?_ (lanes, prefixes, lane) ⟨hl, hfit⟩
  rintro ⟨L, P, k⟩ ⟨hk, hf⟩
  dsimp only at hk hf ⊢
  unfold adler32.run_sums_loop0_loop0.body
  simp only [lift]
  have h4 : adler32.LANES.val = 4 := by simp [adler32.LANES]
  split
  · rename_i hlt
    have hk4 : k.val < 4 := by scalar_tac
    have hfk := hf k.val hk4 (Nat.le_refl _)
    rw [lane4_eq _ _ hk4, lane4_eq _ _ hk4, byte4_eq _ _ hk4] at hfk
    have hfrom := core.convert.num.FromU32U8.from_val_eq
    step*
    · rw [i5_post, i4_post, lanes1_post]
      simp only [Std.Array.set_val_eq, List.getElem_set_self]
      rw [i3_post, hfrom, i2_post, i_post]; scalar_tac
    · have hi3 : i3.val = lane4 L k.val + byte4 g k.val := by
        rw [lane4_eq _ _ hk4, byte4_eq _ _ hk4, i3_post, hfrom, i2_post, i_post]
      have hi6 : i6.val = lane4 P k.val + lane4 L k.val + byte4 g k.val := by
        rw [i6_post, i5_post, i4_post, lanes1_post]
        simp only [Std.Array.set_val_eq, List.getElem_set_self]
        rw [hi3]; simp only [lane4_eq _ _ hk4, byte4_eq _ _ hk4] at *; omega
      have hset : ∀ (a : Std.Array Std.U32 4#usize) x o, lane4 (a.set k x) o =
          if o = k.val then x.val else lane4 a o := fun a x o => lane4_set a k x o hk4
      simp only [Steps]
      refine ⟨⟨by scalar_tac, fun o ho hko => ?_⟩, by scalar_tac, fun r hr o ho => ?_⟩
      · rw [a_post, lanes1_post, hset, hset]
        have : o ≠ k.val := by scalar_tac
        simp only [this, ite_false]; exact hf o ho (by scalar_tac)
      · obtain ⟨h1, h2⟩ := hr o ho
        simp only [a_post, lanes1_post, hset] at h1 h2
        refine ⟨fun hko => ?_, fun hko => ?_⟩
        · by_cases hok : o = k.val
          · subst hok
            have := (h2 (by scalar_tac)).1
            have := (h2 (by scalar_tac)).2
            simp_all
          · have hko' : lane1.val ≤ o := by scalar_tac
            have := h1 hko'
            simp_all
        · have hko' : o < lane1.val := by scalar_tac
          have := h2 hko'
          have : o ≠ k.val := by scalar_tac
          simp_all
  · rename_i hge
    simp only [WP.spec_ok, Steps, LanesDone]
    intro o ho
    exact ⟨fun h => by scalar_tac, fun _ => by simp⟩

/-- Lane `o` of a list of groups, as numbers. -/
def colsOf (gs : List (Std.Array Std.U8 4#usize)) (o : Nat) : List Nat := gs.map (byte4 · o)

theorem byte4_le (g : Std.Array Std.U8 4#usize) (o : Nat) : byte4 g o ≤ 255 := by
  simp only [byte4]; scalar_tac

theorem colsOf_le (gs : List (Std.Array Std.U8 4#usize)) (o : Nat) : ∀ x ∈ colsOf gs o, x ≤ 255 := by
  intro x hx; simp only [colsOf, List.mem_map] at hx; obtain ⟨g, _, rfl⟩ := hx; exact byte4_le g o

theorem colsOf_take_succ (gs : List (Std.Array Std.U8 4#usize)) (o k : Nat) (h : k < gs.length) :
    colsOf (gs.take (k + 1)) o = colsOf (gs.take k) o ++ [byte4 gs[k] o] := by
  simp only [colsOf, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.map_append,
    List.map_cons, List.map_nil]

theorem colsOf_length (gs : List (Std.Array Std.U8 4#usize)) (o : Nat) :
    (colsOf gs o).length = gs.length := by simp [colsOf]

/-- What the groups' loop keeps: each lane holds its column's sum, and its prefix sums plus its
column's index-weighted sum make the groups' count times the lane. -/
def GroupsSoFar (gs : List (Std.Array Std.U8 4#usize)) (k : Nat)
    (L P : Std.Array Std.U32 4#usize) : Prop :=
  ∀ o < 4, lane4 L o = (colsOf (gs.take k) o).sum ∧
    lane4 P o + isumFrom 0 (colsOf (gs.take k) o) = k * lane4 L o

abbrev GroupState := Std.Array Std.U32 4#usize × Std.Array Std.U32 4#usize × Std.Usize

theorem groups_spec (groups : Slice (Std.Array Std.U8 4#usize)) (hn : groups.length ≤ 1388)
    (L P : Std.Array Std.U32 4#usize) (k : Std.Usize) (hk : k.val ≤ groups.length)
    (hinv : GroupsSoFar groups.val k.val L P) :
    adler32.run_sums_loop0 L P groups k ⦃ r => GroupsSoFar groups.val groups.length r.1 r.2 ⦄ := by
  unfold adler32.run_sums_loop0
  refine loop_run _ (fun x : GroupState => groups.length - x.2.2.val)
    (fun x : GroupState => x.2.2.val ≤ groups.length ∧ GroupsSoFar groups.val x.2.2.val x.1 x.2.1)
    (fun (_ : GroupState) (r : Std.Array Std.U32 4#usize × Std.Array Std.U32 4#usize) =>
      GroupsSoFar groups.val groups.length r.1 r.2) ?_ (L, P, k) ⟨hk, hinv⟩
  rintro ⟨L, P, k⟩ ⟨hk, hinv⟩
  dsimp only at hk hinv ⊢
  unfold adler32.run_sums_loop0.body
  simp only [Slice.len]
  split
  · rename_i hlt
    have hkl : k.val < groups.val.length := by scalar_tac
    have hfit : ∀ o < 4, 0 ≤ o → lane4 P o + lane4 L o + byte4 groups.val[k.val] o ≤ 4294967295 := by
      intro o ho _
      obtain ⟨hL, hP⟩ := hinv o ho
      have hs := sum_le _ (colsOf_le (groups.val.take k.val) o)
      rw [colsOf_length, List.length_take, ← hL] at hs
      have hb := byte4_le groups.val[k.val] o
      have hk1 : k.val ≤ 1388 := by scalar_tac
      have hm : min k.val groups.val.length ≤ 1388 := by omega
      have hkL : k.val * lane4 L o ≤ 1388 * (255 * 1388) :=
        Nat.mul_le_mul hk1 (by omega)
      omega
    step*
    step with lanes_spec
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, fun o ho => ?_⟩, by scalar_tac, fun _ h => h⟩
    obtain ⟨hL, hP⟩ := hinv o ho
    have hlp : LanesDone _ _ _ := ‹LanesDone _ _ _›
    obtain ⟨h1, h2⟩ := (hlp o ho).1 (by simp)
    simp only at h1 h2
    have hat : at1.val = k.val + 1 := by scalar_tac
    rw [hat, colsOf_take_succ _ _ _ hkl, List.sum_append, isumFrom_append, colsOf_length,
      List.length_take, Nat.min_eq_left (Nat.le_of_lt hkl)]
    rw [group_post] at h1 h2
    simp only [List.sum_cons, List.sum_nil, isumFrom, Nat.add_zero, h1, h2, Nat.zero_add]
    constructor
    · omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← hP]; omega
  · rename_i hge
    simp only [WP.spec_ok, Steps]
    have : k.val = groups.length := by scalar_tac
    rw [← this]; exact hinv

/-- `f 0 + … + f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_mono (f : Nat → Nat) {m n : Nat} (h : m ≤ n) : sumTo f m ≤ sumTo f n := by
  induction n with
  | zero => simp_all
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := ih (by omega); simp only [sumTo]; omega
    · rw [h]

abbrev OffsetState := Std.U32 × Std.U32 × Std.U32

/-- The offsets' loop folds each lane's sum into the run's total, and each lane's index-weighted
sum, four apart from the lane's offset, into the run's. -/
theorem offsets_spec (L P : Std.Array Std.U32 4#usize) (count : Std.U32) (I : Nat → Nat)
    (hc : count.val ≤ 1388) (hL : ∀ o < 4, lane4 L o ≤ 255 * 1388)
    (hI : ∀ o < 4, lane4 P o + I o = count.val * lane4 L o)
    (hT : sumTo (lane4 L) 4 ≤ 4294967295)
    (hX : sumTo (fun o => 4 * I o + o * lane4 L o) 4 ≤ 4294967295)
    (total indexed offset : Std.U32) (ho : offset.val ≤ 4)
    (ht : total.val = sumTo (lane4 L) offset.val)
    (hx : indexed.val = sumTo (fun o => 4 * I o + o * lane4 L o) offset.val) :
    adler32.run_sums_loop1 L P count total indexed offset ⦃ r =>
      r.1.val = sumTo (lane4 L) 4 ∧ r.2.val = sumTo (fun o => 4 * I o + o * lane4 L o) 4 ⦄ := by
  unfold adler32.run_sums_loop1
  refine loop_run _ (fun x : OffsetState => 4 - x.2.2.val)
    (fun x : OffsetState => x.2.2.val ≤ 4 ∧ x.1.val = sumTo (lane4 L) x.2.2.val ∧
      x.2.1.val = sumTo (fun o => 4 * I o + o * lane4 L o) x.2.2.val)
    (fun (_ : OffsetState) (r : Std.U32 × Std.U32) =>
      r.1.val = sumTo (lane4 L) 4 ∧ r.2.val = sumTo (fun o => 4 * I o + o * lane4 L o) 4)
    ?_ (total, indexed, offset) ⟨ho, ht, hx⟩
  rintro ⟨t, x, k⟩ ⟨hk, ht, hx⟩
  dsimp only at hk ht hx ⊢
  unfold adler32.run_sums_loop1.body
  have h4 : adler32.LANES_U32.val = 4 := by simp [adler32.LANES_U32]
  split
  · rename_i hlt
    have hk4 : k.val < 4 := by scalar_tac
    have hLk := hL k.val hk4
    have hIk := hI k.val hk4
    have hTk : sumTo (lane4 L) k.val + lane4 L k.val ≤ sumTo (lane4 L) 4 :=
      sumTo_mono (lane4 L) (show k.val + 1 ≤ 4 by omega)
    have hXk : sumTo (fun o => 4 * I o + o * lane4 L o) k.val + (4 * I k.val + k.val * lane4 L k.val)
        ≤ sumTo (fun o => 4 * I o + o * lane4 L o) 4 :=
      sumTo_mono (fun o => 4 * I o + o * lane4 L o) (show k.val + 1 ≤ 4 by omega)
    have hcL : count.val * lane4 L k.val ≤ 1388 * (255 * 1388) := Nat.mul_le_mul hc hLk
    have hkL : k.val * lane4 L k.val ≤ 3 * (255 * 1388) := Nat.mul_le_mul (by omega) hLk
    have hcast : ∀ y : Std.U32, (UScalar.cast .Usize y).val = y.val := fun y => by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := y.hBounds; scalar_tac)
    have hLv := lane4_eq L k.val hk4
    have hPv := lane4_eq P k.val hk4
    step*
    simp only [Steps]
    have hoff : offset1.val = k.val + 1 := by scalar_tac
    refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
    · rw [hoff, sumTo, ← ht, total1_post]
      subst lane_post i_post
      simp only [hcast]; rw [← hLv]
    · rw [hoff, sumTo, ← hx, indexed1_post, i6_post, i5_post, i4_post, i3_post, i2_post, h4]
      subst prefix_post lane_post i1_post i_post
      simp only [hcast]
      rw [← hLv, ← hPv]
      have : count.val * lane4 L k.val - lane4 P k.val = I k.val := by omega
      rw [this]
  · simp only [WP.spec_ok, Steps]
    have : k.val = 4 := by scalar_tac
    rw [this] at ht hx; exact ⟨ht, hx⟩

theorem nats_take_succ (l : List Std.U8) (n : Nat) (h : n < l.length) :
    (nats l).take (n + 1) = (nats l).take n ++ [l[n].val] := by
  simp [nats, List.take_add_one, List.getElem?_eq_getElem h]

theorem isumFrom_take_le (k n : Nat) (l : List Nat) : isumFrom k (l.take n) ≤ isumFrom k l := by
  conv => rhs; rw [← List.take_append_drop n l]
  rw [isumFrom_append]; omega

theorem sum_take_le (n : Nat) (l : List Nat) : (l.take n).sum ≤ l.sum := by
  conv => rhs; rw [← List.take_append_drop n l]
  rw [List.sum_append]; omega

abbrev TailState := Std.U32 × Std.U32 × Std.Usize

/-- The tail's loop adds the bytes after the last whole group, each weighted by its index. -/
theorem tail_spec (tail : Slice Std.U8) (ht4 : tail.length < 4) (first : Std.U32)
    (hf : first.val + 4 ≤ 4294967295) (T0 X0 : Nat)
    (hT : T0 + (nats tail.val).sum ≤ 4294967295)
    (hX : X0 + isumFrom first.val (nats tail.val) ≤ 4294967295)
    (total indexed : Std.U32) (k : Std.Usize) (hk : k.val ≤ tail.length)
    (ht : total.val = T0 + ((nats tail.val).take k.val).sum)
    (hx : indexed.val = X0 + isumFrom first.val ((nats tail.val).take k.val)) :
    adler32.run_sums_loop2 tail total indexed first k ⦃ r =>
      r.1.val = T0 + (nats tail.val).sum ∧ r.2.val = X0 + isumFrom first.val (nats tail.val) ⦄ := by
  unfold adler32.run_sums_loop2
  refine loop_run _ (fun x : TailState => tail.length - x.2.2.val)
    (fun x : TailState => x.2.2.val ≤ tail.length ∧
      x.1.val = T0 + ((nats tail.val).take x.2.2.val).sum ∧
      x.2.1.val = X0 + isumFrom first.val ((nats tail.val).take x.2.2.val))
    (fun (_ : TailState) (r : Std.U32 × Std.U32) =>
      r.1.val = T0 + (nats tail.val).sum ∧ r.2.val = X0 + isumFrom first.val (nats tail.val))
    ?_ (total, indexed, k) ⟨hk, ht, hx⟩
  rintro ⟨t, x, k⟩ ⟨hk, ht, hx⟩
  dsimp only at hk ht hx ⊢
  unfold adler32.run_sums_loop2.body
  simp only [Slice.len]
  split
  · rename_i hlt
    have hkl : k.val < tail.val.length := by scalar_tac
    have hsucc := nats_take_succ tail.val k.val hkl
    have hTk := sum_take_le (k.val + 1) (nats tail.val)
    have hXk := isumFrom_take_le first.val (k.val + 1) (nats tail.val)
    rw [hsucc, List.sum_append] at hTk
    rw [hsucc, isumFrom_append] at hXk
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, isumFrom, List.length_take, nats,
      List.length_map, Nat.min_eq_left (Nat.le_of_lt hkl)] at hTk hXk
    have hfrom := core.convert.num.FromU32U8.from_val_eq
    simp only [lift]
    step*
    all_goals
      obtain ⟨y, hy, hyv⟩ := r_post (by scalar_tac)
      subst hy i1_post
      simp only [core.result.Result.unwrap_or_ok, hfrom] at *
      simp only [nats, List.length_map] at hTk hXk ht hx hT hX ⊢
      try rw [i3_post, hyv] at i4_post
    all_goals try scalar_tac
    · simp only [Steps, List.length_map]
      have hat : at1.val = k.val + 1 := by scalar_tac
      refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
      · rw [hat, ← nats, hsucc, List.sum_append]; simp only [nats] at *; simp; omega
      · rw [hat, ← nats, hsucc, isumFrom_append]; simp only [nats] at *
        simp [isumFrom, List.length_take, Nat.min_eq_left (Nat.le_of_lt hkl)]; omega
  · simp only [WP.spec_ok, Steps]
    have : k.val = tail.length := by scalar_tac
    have htk : (nats tail.val).take k.val = nats tail.val := by
      rw [List.take_of_length_le]; simp [nats]; scalar_tac
    rw [htk] at ht hx; exact ⟨ht, hx⟩

theorem chunksOf_flatten (l : List Std.U8) :
    ((chunksOf 4#usize (by simp) l).map (·.val)).flatten = l.take (l.length / 4 * 4) := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    unfold chunksOf
    split
    · rename_i hle
      have hm : (4#usize : Std.Usize).val = 4 := by simp
      simp only [hm] at hle ⊢
      simp only [List.map_cons, List.flatten_cons, Std.Array.make_val]
      rw [ih (l.length - 4) (by omega) (l.drop 4) (by simp)]
      have e : l.length / 4 * 4 = 4 + (l.length - 4) / 4 * 4 := by omega
      rw [← h, e, List.take_add]
    · rename_i hlt
      simp only [List.map_nil, List.flatten_nil]
      have : l.length / 4 * 4 = 0 := by simp at hlt; omega
      rw [← h, this, List.take_zero]

theorem chunk_vals (gs : List (Std.Array Std.U8 4#usize)) (o : Nat) :
    (gs.map (fun g => nats g.val)).map (·.getD o 0) = colsOf gs o := by
  simp only [colsOf, List.map_map]
  apply List.map_congr_left
  intro g _
  simp [nats, byte4, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases g.val[o]? <;> simp

theorem chunk_lengths (gs : List (Std.Array Std.U8 4#usize)) :
    ∀ g ∈ gs.map (fun g => nats g.val), g.length = 4 := by
  intro g hg; simp only [List.mem_map] at hg; obtain ⟨a, _, rfl⟩ := hg; simp [nats]

theorem flatten_nats (gs : List (Std.Array Std.U8 4#usize)) :
    (gs.map (fun g => nats g.val)).flatten = nats (gs.map (·.val)).flatten := by
  simp [nats, List.map_flatten]; rfl

theorem sumTo_four (f : Nat → Nat) : sumTo f 4 = f 0 + f 1 + f 2 + f 3 := by simp [sumTo]

/-- `run_sums` returns a run's byte sum and its index-weighted sum. -/
@[step]
theorem run_sums_spec (run : Slice Std.U8) (h : run.length ≤ 5552) :
    adler32.run_sums run ⦃ r =>
      r.1.val = (nats run.val).sum ∧ r.2.val = isumFrom 0 (nats run.val) ⦄ := by
  unfold adler32.run_sums
  have h4 : 0 < (4#usize : Std.Usize).val := by simp
  simp only [Slice.len, core.slice.Slice.as_chunks, dif_pos h4]
  have hRB : adler32.RUN_BYTES.val = 5552 := by simp [adler32.RUN_BYTES]
  have h4v : (4#usize : Std.Usize).val = 4 := by simp
  have hl4 : (adler32.LANES_U32).val = 4 := by simp [adler32.LANES_U32]
  -- the run as its whole groups and its tail
  have hGl : (chunksOf 4#usize h4 run.val).length = run.length / 4 := by
    rw [chunksOf_length, h4v]
  have hsplit : nats run.val = nats ((chunksOf 4#usize h4 run.val).map (·.val)).flatten ++
      nats (run.val.drop (run.val.length / 4 * 4)) := by
    rw [chunksOf_flatten, ← List.map_append, List.take_append_drop]
  have hbytes : ∀ x ∈ nats run.val, x ≤ 255 := by
    intro x hx; simp only [nats, List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx; scalar_tac
  have hisum := isum_run_fits _ hbytes (by simp [nats]; scalar_tac)
  have hsum : (nats run.val).sum ≤ 255 * 5552 := by
    have := sum_le _ hbytes
    have hl : (nats run.val).length = run.length := by simp [nats]
    rw [hl] at this; scalar_tac
  step*
  obtain ⟨c, hc, hcv⟩ := r_post (by simp [Slice.length, Slice.from_val, hGl]; scalar_tac)
  subst hc
  simp only [core.result.Result.unwrap_or_ok] at count_post
  subst count_post
  have hcv' : count.val = run.length / 4 := by rw [hcv]; simp [Slice.length, Slice.from_val, hGl]
  have hz : ∀ o < 4, lane4 (Std.Array.repeat 4#usize 0#u32) o = 0 := by
    intro o ho
    rw [lane4, Std.Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      if_pos (by rw [h4v]; exact ho)]
    rfl
  apply WP.spec_bind (groups_spec _ (by simp [Slice.length, Slice.from_val, hGl]; scalar_tac) _ _
    0#usize (by simp) (fun o ho => by simp [hz o ho, colsOf, isumFrom]))
  rintro ⟨L, P⟩ hLP
  simp only [Slice.from_val, Slice.length, hGl] at hLP
  -- the whole groups' sums by lanes
  have hsums := flatten_sums _ (chunk_lengths (chunksOf 4#usize h4 run.val)) 0
  simp only [col, chunk_vals, flatten_nats, Nat.mul_zero] at hsums
  obtain ⟨hF, hFi⟩ := hsums
  have hLv : ∀ o < 4, lane4 L o = (colsOf (chunksOf 4#usize h4 run.val) o).sum := fun o ho => by
    have := (hLP o ho).1; rwa [List.take_of_length_le (by simp [hGl])] at this
  have hPv : ∀ o < 4, lane4 P o + isumFrom 0 (colsOf (chunksOf 4#usize h4 run.val) o) =
      count.val * lane4 L o := fun o ho => by
    have := (hLP o ho).2; rwa [List.take_of_length_le (by simp [hGl]), ← hcv'] at this
  have hT : sumTo (lane4 L) 4 = (nats ((chunksOf 4#usize h4 run.val).map (·.val)).flatten).sum := by
    rw [sumTo_four, hF, hLv 0 (by omega), hLv 1 (by omega), hLv 2 (by omega), hLv 3 (by omega)]
  have hX : sumTo (fun o => 4 * isumFrom 0 (colsOf (chunksOf 4#usize h4 run.val) o) + o * lane4 L o) 4
      = isumFrom 0 (nats ((chunksOf 4#usize h4 run.val).map (·.val)).flatten) := by
    rw [sumTo_four, hFi, hLv 0 (by omega), hLv 1 (by omega), hLv 2 (by omega), hLv 3 (by omega)]
    omega
  have hTl := congrArg List.sum hsplit
  rw [List.sum_append] at hTl
  have hXl := congrArg (isumFrom 0) hsplit
  rw [isumFrom_append] at hXl
  have hFl : (nats ((chunksOf 4#usize h4 run.val).map (·.val)).flatten).length = 4 * count.val := by
    simp only [nats, List.length_map]; rw [chunksOf_flatten]; simp [hcv', Slice.length]; omega
  rw [hFl, Nat.zero_add] at hXl
  apply WP.spec_bind (offsets_spec L P count
    (fun o => isumFrom 0 (colsOf (chunksOf 4#usize h4 run.val) o))
    (by scalar_tac)
    (fun o ho => by
      rw [hLv o ho]
      have := sum_le _ (colsOf_le (chunksOf 4#usize h4 run.val) o)
      rw [colsOf_length, hGl] at this; omega)
    hPv (by rw [hT]; omega) (by rw [hX]; omega) 0#u32 0#u32 0#u32 (by simp) (by simp [sumTo])
    (by simp [sumTo]))
  rintro ⟨total, indexed⟩ ⟨ht, hx⟩
  simp only at ht hx
  step*
  apply WP.spec_mono (tail_spec _ ?_ first ?_ (sumTo (lane4 L) 4)
    (sumTo (fun o => 4 * isumFrom 0 (colsOf (chunksOf 4#usize h4 run.val) o) + o * lane4 L o) 4)
    ?_ ?_ total indexed 0#usize (by simp) (by simp [ht]) (by simp [hx, isumFrom]))
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [Slice.from_val, h4v] at ha hb ⊢
    rw [ha, hb, hT, hX]
    constructor
    · rw [hTl]
    · rw [hXl, first_post, hl4, Nat.mul_comm]
  · simp [Slice.length, Slice.from_val]; omega
  · scalar_tac
  · simp only [Slice.from_val, h4v]; rw [hT]; omega
  · simp only [Slice.from_val, h4v]; rw [hX, first_post, hl4, Nat.mul_comm]; omega

theorem tryFrom_ok {src : UScalarTy} (tgt : UScalarTy) (i : UScalar src) (h : i.val ≤ UScalar.max tgt) :
    ∃ x, core.num.tryFromUScalar tgt i = ok (.Ok x) ∧ x.val = i.val := by
  refine ⟨UScalar.cast tgt i, by simp [core.num.tryFromUScalar, h], ?_⟩
  rw [UScalar.cast_val_eq]
  have := Nat.two_pow_pos tgt.numBits
  exact Nat.mod_eq_of_lt (by simp [UScalar.max] at h; omega)

@[step]
theorem u64_try_from_spec (i : Std.Usize) :
    U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i ⦃ r =>
      ∃ x : Std.U64, r = .Ok x ∧ x.val = i.val ⦄ := by
  obtain ⟨x, hx, hv⟩ := tryFrom_ok .U64 i (by
    have := i.hBounds
    have h64 : UScalarTy.Usize.numBits ≤ 64 := by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
    have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h64
    simp only [UScalar.max, UScalarTy.numBits]; omega)
  simp only [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, hx, WP.spec_ok]
  exact ⟨x, rfl, hv⟩

abbrev PortableState := Std.U64 × Std.U64 × Slice Std.U8

/-- The portable loop: from reduced sums, RFC 1950's sums after the bytes. -/
theorem portable_loop_spec (low high : Std.U64) (rest : Slice Std.U8)
    (hl : low.val < 65521) (hh : high.val < 65521) :
    adler32.portable_loop low high rest ⦃ r =>
      (r.1.val, r.2.val) = (nats rest.val).foldl adlerStep (low.val, high.val) ⦄ := by
  unfold adler32.portable_loop
  refine loop_run _ (fun x : PortableState => x.2.2.length)
    (fun x : PortableState => x.1.val < 65521 ∧ x.2.1.val < 65521)
    (fun (x : PortableState) (r : Std.U64 × Std.U64) =>
      (r.1.val, r.2.val) = (nats x.2.2.val).foldl adlerStep (x.1.val, x.2.1.val))
    ?_ (low, high, rest) ⟨hl, hh⟩
  rintro ⟨lo, hi, rest⟩ ⟨hl, hh⟩
  dsimp only at hl hh ⊢
  unfold adler32.portable_loop.body
  have hRB : adler32.RUN_BYTES.val = 5552 := by simp [adler32.RUN_BYTES]
  have hM : (core.convert.num.FromU64U32.from adler32.MODULUS).val = 65521 := by
    rw [core.convert.num.FromU64U32.from_val_eq]; simp [adler32.MODULUS]
  simp only [core.slice.Slice.is_empty, lift, Slice.len, core.cmp.impls.OrdUsize.min]
  by_cases he : rest.val.length = 0
  · have : rest.val = [] := List.eq_nil_of_length_eq_zero he
    simp [he, Steps, this]
  · simp only [he, decide_false, Bool.false_eq_true, ite_false, bind_ok]
    have hfrom := core.convert.num.FromU64U32.from_val_eq
    generalize hn : (if adler32.RUN_BYTES < Usize.ofNatCore rest.val.length _ then adler32.RUN_BYTES
      else Usize.ofNatCore rest.val.length _) = n
    have hn1 : n.val = min rest.length 5552 := by
      rw [← hn]; split <;> simp [Slice.length] at * <;> omega
    step*
    all_goals try subst r_post
    all_goals try simp only [core.result.Result.unwrap_or_ok, hfrom] at *
    all_goals (
      have hrl : (nats run.val).length = run.length := by simp [nats, Slice.length]
      have hb : ∀ x ∈ nats run.val, x ≤ 255 := by
        intro x hx; simp only [nats, List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx; scalar_tac
      have htot := sum_le _ hb
      have hil := isumFrom_le 0 (nats run.val)
      rw [hrl] at htot hil
      simp only [Nat.zero_add] at hil
      have hr5 : run.length ≤ 5552 := by scalar_tac
      have hx : x.val = run.length := by rw [r_post1]; simp [Slice.length])
    all_goals try (
      have hxi : x.val * i4.val ≤ 5552 * (65521 + 255 * 5552) := Nat.mul_le_mul (by omega) (by omega)
      have hxs : run.length * (nats run.val).sum ≤ x.val * i4.val := by
        rw [hx]; exact Nat.mul_le_mul_left _ (by omega)
      scalar_tac)
    simp only [Steps]
    have hn0 : 1 ≤ n.val := by
      have : 0 < rest.length := by simp only [Slice.length]; omega
      omega
    have hsplit : nats rest.val = nats run.val ++ nats after.val := by
      rw [run_post2, run_post3, ← List.map_append, List.take_append_drop]
    have hfold := fold_run (nats run.val) lo.val hi.val hl hh
    rw [hrl] at hfold
    have hlow : low1.val = (lo.val + (nats run.val).sum) % 65521 := by
      rw [low1_post, i11_post, hM, total_post]
    have hhigh : high1.val = (hi.val + run.length * (lo.val + (nats run.val).sum) -
        isumFrom 0 (nats run.val)) % 65521 := by
      rw [high1_post, i8_post, i6_post, i5_post, i4_post, hM, hx, total_post, total_post1]
    refine ⟨⟨?_, ?_⟩, ?_, fun y hy => ?_⟩
    · rw [hlow]; exact Nat.mod_lt _ (by omega)
    · rw [hhigh]; exact Nat.mod_lt _ (by omega)
    · scalar_tac
    · rw [hy, hsplit, fold_append, hfold, ← hlow, ← hhigh]

theorem fold_reduced (l : List Nat) : ∀ s : Nat × Nat, s.1 < 65521 → s.2 < 65521 →
    (l.foldl adlerStep s).1 < 65521 ∧ (l.foldl adlerStep s).2 < 65521 := by
  induction l with
  | nil => intro s h1 h2; exact ⟨h1, h2⟩
  | cons b t ih =>
    intro s _ _
    exact ih _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

/-- The portable Adler-32: from a check whose two sums are reduced, RFC 1950's check after the
bytes. -/
theorem portable_spec (check : Std.U32) (bytes : Slice Std.U8)
    (hlo : check.val % 65536 < 65521) (hhi : check.val / 65536 < 65521) :
    adler32.portable check bytes ⦃ r =>
      r.val = pack ((nats bytes.val).foldl adlerStep (check.val % 65536, check.val / 65536)) ⦄ := by
  unfold adler32.portable
  have hfrom := core.convert.num.FromU64U32.from_val_eq
  have hM : (core.convert.num.FromU64U32.from adler32.MODULUS).val = 65521 := by
    rw [hfrom]; simp [adler32.MODULUS]
  simp only [lift, bind_ok]
  have hand : (check &&& 65535#u32).val = check.val % 65536 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod check.val 16
  step*
  have hi1 : i1.val = check.val / 65536 := by rw [i1_post, Nat.shiftRight_eq_div_pow]
  apply WP.spec_bind (portable_loop_spec _ _ bytes (by rw [hfrom, hand]; exact hlo)
    (by rw [hfrom, hi1]; exact hhi))
  rintro ⟨lo, hi⟩ hfold
  simp only [hfrom, hand, hi1] at hfold
  have hred := fold_reduced (nats bytes.val) (check.val % 65536, check.val / 65536) hlo hhi
  rw [← hfold] at hred ⊢
  obtain ⟨hl, hh⟩ := hred
  simp only at hl hh ⊢
  step*
  have hor : (i4 ||| lo).val = hi.val * 65536 + lo.val := by
    have h : hi.val <<< 16 < U64.size := by
      rw [Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; omega
    rw [UScalar.val_or, i4_post, Nat.mod_eq_of_lt h,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.val < 2 ^ 16), Nat.shiftLeft_eq]
  obtain ⟨x, hx, hxv⟩ := tryFrom_ok .U32 (i4 ||| lo) (by
    have h32 : UScalar.max .U32 = 4294967295 := by rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
    rw [h32]; omega)
  simp only [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, hx, bind_ok, WP.spec_ok,
    core.result.Result.unwrap_or_ok, pack]
  rw [hxv, hor]

theorem nats_append (a b : List Std.U8) : nats (a ++ b) = nats a ++ nats b := List.map_append

theorem unpack_pack (s : Nat × Nat) (h : s.1 < 65536) : unpack (pack s) = s := by
  obtain ⟨a, b⟩ := s
  simp only [unpack, pack] at h ⊢
  congr 1 <;> omega

/-- RFC 1950's check of a list of bytes, as the specification computes it. -/
theorem spec_adler32_eq (l : List Std.U8) :
    Inflate.Spec.adler32 (bytesOf l) = pack ((nats l).foldl adlerStep (1, 0)) := by
  have hb : ∀ b : Std.U8, (UInt8.ofNat b.val).toNat = b.val := fun b => by
    have := b.hBounds; simp
  have hfold : ∀ (l : List Std.U8) (s : Nat × Nat),
      (l.map (fun b => UInt8.ofNat b.val)).foldl
        (fun s byte => ((s.1 + byte.toNat) % 65521, (s.2 + (s.1 + byte.toNat) % 65521) % 65521)) s
      = (nats l).foldl adlerStep s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons b t ih =>
      intro s
      simp only [List.map_cons, List.foldl_cons, nats, hb] at ih ⊢
      rw [ih]; rfl
  unfold Inflate.Spec.adler32
  rw [byteArray_foldl]
  simp only [bytesOf, List.toList_toArray]
  rw [hfold, pack]

/-- A check RFC 1950 computes has its two sums reduced. -/
theorem spec_adler32_reduced (l : List Std.U8) :
    (unpack (Inflate.Spec.adler32 (bytesOf l))).1 < 65521 ∧
      (unpack (Inflate.Spec.adler32 (bytesOf l))).2 < 65521 ∧
      unpack (Inflate.Spec.adler32 (bytesOf l)) = (nats l).foldl adlerStep (1, 0) := by
  have h := fold_reduced (nats l) (1, 0) (by decide) (by decide)
  rw [spec_adler32_eq, unpack_pack _ (by omega)]
  exact ⟨h.1, h.2, rfl⟩

/-- The portable Adler-32 continues RFC 1950's check: given the check of the bytes before, it
returns the check of those bytes followed by these, so any split of the input into calls gives
RFC 1950's check of the whole. -/
theorem portable_rfc1950 (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.adler32 (bytesOf prev)) (bytes : Slice Std.U8) :
    adler32.portable check bytes ⦃ r =>
      r.val = Inflate.Spec.adler32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := spec_adler32_reduced prev
  rw [← hc] at h1 h2 h3
  apply WP.spec_mono (portable_spec check bytes h1 h2)
  intro r hr
  rw [hr, spec_adler32_eq, nats_append, fold_append, ← h3]
  rfl

/-- From the initial check 1, the portable Adler-32 returns RFC 1950's check of the bytes. -/
theorem portable_rfc1950_initial (bytes : Slice Std.U8) :
    adler32.portable 1#u32 bytes ⦃ r => r.val = Inflate.Spec.adler32 (bytesOf bytes.val) ⦄ := by
  have h := portable_rfc1950 [] 1#u32 (by rw [spec_adler32_eq]; rfl) bytes
  simpa using h

/-- The shipped Adler-32, its NEON kernel taken at its premise, continues RFC 1950's check. -/
theorem adler32_rfc1950_of (kernel : Adler32Kernel) (prev : List Std.U8) (check : Std.U32)
    (hc : check.val = Inflate.Spec.adler32 (bytesOf prev)) (bytes : Slice Std.U8) :
    adler32.adler32 check bytes ⦃ r =>
      r.val = Inflate.Spec.adler32 (bytesOf (prev ++ bytes.val)) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := spec_adler32_reduced prev
  rw [← hc] at h1 h2 h3
  unfold adler32.adler32 arch.adler32
  have hk0 := kernel check bytes h1 h2
  step with hk0
  have hc1 : check1.val = Inflate.Spec.adler32 (bytesOf (prev ++ bytes.val.take done1.val)) := by
    rw [done1_post1, spec_adler32_eq, nats_append, fold_append, ← h3]
  simp only [Slice.len, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  have hd' : done1 ≤ Usize.ofNatCore bytes.val.length (by scalar_tac) := by scalar_tac
  simp only [hd', massert, if_true, bind_ok, done1_post, core.option.Option.unwrap_or_default, ite_true]
  apply WP.spec_mono (portable_rfc1950 _ check1 hc1 (bytes.drop done1))
  intro r hr
  rw [hr, List.append_assoc]
  congr 3
  simp [Slice.drop, Slice.from_val]

end inflate_decoder
