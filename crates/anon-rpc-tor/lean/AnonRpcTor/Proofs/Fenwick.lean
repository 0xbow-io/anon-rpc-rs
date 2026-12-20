/-
The Fenwick tree of `path::select` (`src/path/select.rs`) against the weighted draw of
`Spec.Fenwick`.

`find_spec`: for a tree that holds the Fenwick invariant over weights `w` (`Spec.FenwickInv`)
and a target below the total, `Fenwick::find` returns `Spec.draw w target`, the first index
whose prefix sum exceeds the target. With `Spec.draw_count`, a target drawn uniformly below the
total picks each index with probability its weight over the total. The bound `w.length ≤ 65536`
is `RELAYS_MAX`, under which no index sum overflows a 32-bit or 64-bit `usize` and the loop's
`usize::BITS` passes outlast the descent (`usize_bits_ge`).

`find_body_spec` steps one pass of the descent: it keeps `FindInv`, whose last clause says the
answer lies in `[pos, pos + span s)`, and halves the step.

`remove_spec`: for a tree that holds the invariant over `w` with a total equal to `w`'s sum, and a
weight no more than `w`'s at `position`, `Fenwick::remove` leaves a tree that holds the invariant
over `Spec.lowered`, the weights with that weight taken off `position`, and a total equal to their
sum. `lowest_bit_spec` reads `i & i.wrapping_neg()` as the lowest set bit (`lowbit_nat`, through
`Nat.testBit`). The loop's `usize::BITS` passes outlast the walk because each pass raises the
block level by one or more and an index of level 18 is past `2 * 65536`.
-/
import AnonRpcTor.Funs
import AnonRpcTor.Spec.Fenwick
import AnonRpcTor.Proofs.Octets

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec

/-- The tree's entries as numbers. -/
abbrev vals (v : alloc.vec.Vec Std.U64) : List Nat := v.val.map (·.val)

/-- The width of the range of positions the descent still has to decide. -/
def span (s : Nat) : Nat := if s = 0 then 1 else 2 * s

/-- What holds before each pass of `find`'s loop. -/
def FindInv (w : List Nat) (target : Nat) (e st pos rem s : Nat) : Prop :=
  st ≤ e ∧ s < 2 ^ (e - st) ∧ s ≤ 65536 ∧ (s = 0 ∨ ∃ k, s = 2 ^ k) ∧ pos ≤ w.length ∧
    pos % span s = 0 ∧
    prefixSum w pos ≤ target ∧ rem = target - prefixSum w pos ∧
    (w.length < pos + span s ∨ target < prefixSum w (pos + span s))

/-- Where `find`'s loop ends: the position's prefix is at most the target and the next one
exceeds it, or the position is the last. -/
def FindDone (w : List Nat) (target pos : Nat) : Prop :=
  pos ≤ w.length ∧ prefixSum w pos ≤ target ∧
    (w.length < pos + 1 ∨ target < prefixSum w (pos + 1))

theorem findDone_of_zero {w : List Nat} {target e st pos rem : Nat}
    (h : FindInv w target e st pos rem 0) : FindDone w target pos := by
  obtain ⟨_, _, _, _, hpos, _, hP, _, hb⟩ := h
  exact ⟨hpos, hP, by simpa [span] using hb⟩

/-- The entry at `pos + 2^k` is the sum of the weights in `[pos, pos + 2^k)`. -/
theorem entry_eq {t : alloc.vec.Vec Std.U64} {w : List Nat} (hinv : FenwickInv (vals t) w)
    {pos k : Nat} (hmod : pos % 2 ^ (k + 1) = 0) (hle : pos + 2 ^ k ≤ w.length) :
    (t.val[pos + 2 ^ k]!).val + prefixSum w pos = prefixSum w (pos + 2 ^ k) := by
  have := hinv.2 k pos hmod hle
  have hlen : pos + 2 ^ k < t.val.length := by
    have := hinv.1; simp only [vals, List.length_map] at this; omega
  simp only [vals, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some] at this
  rw [getElem!_pos t.val _ hlen]; exact this

theorem span_half {s k : Nat} (hk : s = 2 ^ k) : span (s / 2) = s := by
  unfold span
  cases k with
  | zero => subst hk; rfl
  | succ k =>
    subst hk
    have : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [this, if_neg (by positivity), pow_succ, Nat.mul_comm]

theorem findInv_half_common {w : List Nat} {target e st pos rem s k : Nat}
    (h : FindInv w target e st pos rem s) (hk : s = 2 ^ k) (hlt : st < e) :
    st + 1 ≤ e ∧ s / 2 < 2 ^ (e - (st + 1)) ∧ s / 2 ≤ 65536 ∧
      (s / 2 = 0 ∨ ∃ k, s / 2 = 2 ^ k) := by
  obtain ⟨_, hslt, hs16, _⟩ := h
  refine ⟨hlt, ?_, by omega, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    have : 2 ^ (e - st) = 2 ^ (e - (st + 1)) * 2 := by
      rw [← pow_succ]; congr 1; omega
    omega
  · cases k with
    | zero => left; subst hk; rfl
    | succ k => right; exact ⟨k, by rw [hk, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]⟩

/-- The descent takes the half `[pos + s, pos + 2s)` when the prefix up to `pos + s` is at most
the target. -/
theorem findInv_take {w : List Nat} {target e st pos rem s k : Nat}
    (h : FindInv w target e st pos rem s) (hk : s = 2 ^ k) (hlt : st < e)
    (hle : pos + s ≤ w.length) (hP : prefixSum w (pos + s) ≤ target) :
    FindInv w target e (st + 1) (pos + s) (target - prefixSum w (pos + s)) (s / 2) := by
  obtain ⟨c1, c2, c3, c4⟩ := findInv_half_common h hk hlt
  obtain ⟨_, _, _, _, _, hmod, _, _, hb⟩ := h
  have hs0 : s ≠ 0 := by rw [hk]; positivity
  simp only [span, hs0, ite_false] at hmod hb
  have hd : s ∣ pos := Nat.dvd_trans (Dvd.intro_left 2 rfl) (Nat.dvd_of_mod_eq_zero hmod)
  refine ⟨c1, c2, c3, c4, hle, ?_, hP, rfl, ?_⟩
  · rw [span_half hk]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hd dvd_rfl)
  · rw [span_half hk, Nat.add_assoc, ← Nat.two_mul]; exact hb

/-- The descent keeps `[pos, pos + s)` when `pos + s` is past the end or its prefix exceeds the
target. -/
theorem findInv_keep {w : List Nat} {target e st pos rem s k : Nat}
    (h : FindInv w target e st pos rem s) (hk : s = 2 ^ k) (hlt : st < e)
    (hb' : w.length < pos + s ∨ target < prefixSum w (pos + s)) :
    FindInv w target e (st + 1) pos rem (s / 2) := by
  obtain ⟨c1, c2, c3, c4⟩ := findInv_half_common h hk hlt
  obtain ⟨_, _, _, _, hpos, hmod, hP, hrem, _⟩ := h
  have hs0 : s ≠ 0 := by rw [hk]; positivity
  simp only [span, hs0, ite_false] at hmod
  have hd : s ∣ pos := Nat.dvd_trans (Dvd.intro_left 2 rfl) (Nat.dvd_of_mod_eq_zero hmod)
  refine ⟨c1, c2, c3, c4, hpos, ?_, hP, hrem, ?_⟩
  · rw [span_half hk]; exact Nat.mod_eq_zero_of_dvd hd
  · rw [span_half hk]; exact hb'

theorem find_body_spec (t : alloc.vec.Vec Std.U64) (w : List Nat) (hinv : FenwickInv (vals t) w)
    (hn : w.length ≤ 65536) (target : Nat) (iter : core.ops.range.Range Std.U32)
    (pos : Std.Usize) (rem : Std.U64) (s : Std.Usize)
    (h : FindInv w target iter.end.val iter.start.val pos.val rem.val s.val) :
    path.select.Fenwick.find_loop.body t iter pos rem s ⦃ r =>
      match r with
      | .done y => FindDone w target y.val
      | .cont (iter', pos', rem', s') =>
          iter'.end = iter.end ∧
          FindInv w target iter'.end.val iter'.start.val pos'.val rem'.val s'.val ∧
          iter'.end.val - iter'.start.val < iter.end.val - iter.start.val ⦄ := by
  unfold path.select.Fenwick.find_loop.body
  have hbits := System.Platform.numBits_eq
  step*
  · rename_i hnone
    rw [hnone] at o_post
    split at o_post
    · simp at o_post
    · apply findDone_of_zero
      obtain ⟨hst, hs, rest⟩ := h
      have : iter.end.val - iter.start.val = 0 := by omega
      rw [this, Nat.pow_zero] at hs
      have : s.val = 0 := by omega
      rw [this] at rest
      exact ⟨hst, by simp, rest⟩
  · rename_i hs0
    apply findDone_of_zero
    have : s.val = 0 := by rw [hs0]; rfl
    rw [← this]; exact h
  · rename_i hsome hs0
    rw [hsome] at o_post
    have hlt : iter.start.val < iter.end.val := by
      split at o_post
      · assumption
      · simp at o_post
    simp only [hlt, if_true] at o_post
    obtain ⟨_, hst1⟩ := o_post
    obtain ⟨hst, hslt, hs16, hpow, hpos, hmod, hP, hrem, hb⟩ := h
    have hs0' : s.val ≠ 0 := fun e => hs0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    obtain ⟨k, hk⟩ := hpow.resolve_left hs0'
    simp only [span, hs0', if_false] at hmod hb
    have hinv' : FindInv w target iter.end.val iter.start.val pos.val rem.val s.val :=
      ⟨hst, hslt, hs16, hpow, hpos, by simp [span, hs0', hmod], hP, hrem, by simpa [span, hs0'] using hb⟩
    have hmodk : pos.val % 2 ^ (k + 1) = 0 := by rw [Nat.pow_succ, Nat.mul_comm, ← hk]; exact hmod
    have hlen : t.val.length = w.length + 1 := by
      have := hinv.1; simpa [vals] using this
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, alloc.vec.Vec.deref,
      Slice.getElem?_Usize_eq]
    rcases Nat.lt_or_ge i.val t.val.length with hin | hin
    · have hget : (t.val)[i.val]? = some t.val[i.val] := List.getElem?_eq_getElem hin
      simp only [Slice.from_val, hget]
      have hentry := entry_eq hinv hmodk (show pos.val + 2 ^ k ≤ w.length by omega)
      have hidx : t.val[pos.val + s.val]! = t.val[i.val] := by
        rw [← i_post]; exact getElem!_pos t.val _ hin
      rw [← hk, hidx] at hentry
      split
      · rename_i hwr
        have hwr' : t.val[i.val].val ≤ rem.val := hwr
        step*
        all_goals try (simp only [IScalar.val]; cases hbits <;> simp_all; done)
        refine ⟨o_post1, ?_, by rw [o_post1, hst1]; omega⟩
        have hP' : prefixSum w (pos.val + s.val) ≤ target := by omega
        have hnext := findInv_take hinv' hk hlt (by omega) hP'
        rw [o_post1, hst1, i_post, step1_post, Nat.shiftRight_eq_div_pow, pow_one]
        convert hnext using 2
        omega
      · rename_i hwr
        have hwr' : ¬ t.val[i.val].val ≤ rem.val := hwr
        step*
        all_goals try (simp only [IScalar.val]; cases hbits <;> simp_all; done)
        refine ⟨o_post1, ?_, by rw [o_post1, hst1]; omega⟩
        have hnext := findInv_keep hinv' hk hlt (Or.inr (by omega))
        rw [o_post1, hst1, step1_post, Nat.shiftRight_eq_div_pow, pow_one]
        exact hnext
    · have hget : (t.val)[i.val]? = none := List.getElem?_eq_none hin
      simp only [Slice.from_val, hget]
      step*
      all_goals try (simp only [IScalar.val]; cases hbits <;> simp_all; done)
      refine ⟨o_post1, ?_, by rw [o_post1, hst1]; omega⟩
      have hnext := findInv_keep hinv' hk hlt (Or.inl (by omega))
      rw [o_post1, hst1, step1_post, Nat.shiftRight_eq_div_pow, pow_one]
      exact hnext

theorem find_loop_spec (t : alloc.vec.Vec Std.U64) (w : List Nat) (hinv : FenwickInv (vals t) w)
    (hn : w.length ≤ 65536) (target : Nat) (iter : core.ops.range.Range Std.U32)
    (pos : Std.Usize) (rem : Std.U64) (s : Std.Usize)
    (h : FindInv w target iter.end.val iter.start.val pos.val rem.val s.val) :
    path.select.Fenwick.find_loop iter t pos rem s ⦃ y => FindDone w target y.val ⦄ := by
  unfold path.select.Fenwick.find_loop
  apply loop.spec_decr_nat
    (fun (x : core.ops.range.Range Std.U32 × Std.Usize × Std.U64 × Std.Usize) =>
      x.1.end.val - x.1.start.val)
    (fun x => FindInv w target x.1.end.val x.1.start.val x.2.1.val x.2.2.1.val x.2.2.2.val)
  · rintro ⟨it, p, r, st⟩ hi
    apply WP.spec_mono (find_body_spec t w hinv hn target it p r st hi)
    intro res hr
    cases res with
    | done y => exact hr
    | cont x =>
      obtain ⟨it', p', r', st'⟩ := x
      exact ⟨hr.2.1, hr.2.2⟩
  · exact h

@[step] theorem usize_ilog2_spec (x : Std.Usize) (h : x.val ≠ 0) :
    core.num.Usize.ilog2 x ⦃ r => r.val = Nat.log 2 x.val ⦄ := by
  unfold core.num.Usize.ilog2
  simp only [h, ite_false, WP.spec_ok]
  have hx : x.val < 2 ^ 64 := by
    have hb := x.hBounds
    have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num)
      (by simp only [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> omega)
    omega
  have hlog : Nat.log 2 x.val < 64 := Nat.log_lt_of_lt_pow h hx
  show (BitVec.ofNat 32 (Nat.log 2 x.val)).toNat = _
  rw [BitVec.toNat_ofNat]
  omega

theorem findDone_draw {w : List Nat} {target pos : Nat} (h : FindDone w target pos)
    (ht : target < w.sum) : draw w target = some pos := by
  obtain ⟨hpos, hP, hb⟩ := h
  rw [draw_iff]
  have hlt : pos < w.length := by
    rcases Nat.lt_or_ge pos w.length with h | h
    · exact h
    · have : pos = w.length := by omega
      rw [this, prefixSum_length w (le_refl _)] at hP; omega
  exact ⟨hlt, hP, hb.resolve_left (by omega)⟩

/-- Below `usize`'s width every power of two up to `2^16` fits: `find`'s loop of `usize::BITS`
passes outlasts the descent. -/
theorem usize_bits_ge : 32 ≤ (core.num.Usize.BITS).val := by
  have := System.Platform.numBits_eq
  simp only [core.num.Usize.BITS]
  rcases this with h | h <;> simp [h]

/-- `find` returns the relay a draw of `target` picks (`Spec.draw`): for every target below the
total, the first index whose prefix sum exceeds it. -/
theorem find_spec (f : path.select.Fenwick) (target : Std.U64) (w : List Nat)
    (hinv : FenwickInv (vals f.tree) w) (hn : w.length ≤ 65536) (ht : target.val < w.sum) :
    path.select.Fenwick.find f target ⦃ pos => draw w target.val = some pos.val ⦄ := by
  unfold path.select.Fenwick.find
  have hlen : f.tree.val.length = w.length + 1 := by have := hinv.1; simpa [vals] using this
  have hbits := usize_bits_ge
  have hbits' := System.Platform.numBits_eq
  step*
  have hl : len.val = w.length := by
    rw [len_post, alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
  have hpow : 2 ^ 32 ≤ 2 ^ (core.num.Usize.BITS).val := Nat.pow_le_pow_right (by norm_num) hbits
  have hend : ∀ s : Std.Usize, FindInv w target.val (core.num.Usize.BITS).val 0 0 target.val
      s.val → path.select.Fenwick.find_loop { start := 0#u32, «end» := core.num.Usize.BITS }
        f.tree 0#usize target s ⦃ pos => draw w ↑target = some ↑pos ⦄ := by
    intro s hs
    apply WP.spec_mono (find_loop_spec f.tree w hinv hn target.val _ 0#usize target s hs)
    intro y hy
    exact findDone_draw hy ht
  split
  · rename_i h0
    have : len.val = 0 := by rw [h0]; rfl
    simp only [bind_ok]
    apply hend
    refine ⟨by simp, by simp, by simp, Or.inl rfl, by simp, by simp [span],
      by simp [prefixSum], by simp [prefixSum], Or.inl ?_⟩
    show w.length < 0 + span 0
    simp only [span, ite_true]; omega
  · rename_i h0
    have h0' : len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hlog : Nat.log 2 len.val ≤ 16 := by
      have := Nat.log_mono_right (b := 2) (show len.val ≤ 2 ^ 16 by omega)
      rwa [Nat.log_pow (by norm_num)] at this
    step*
    have hsz : 2 ^ 32 ≤ Usize.size := by
      have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
      have : Usize.max + 1 = Usize.size := by scalar_tac
      omega
    have hle : 2 ^ Nat.log 2 len.val ≤ len.val := Nat.pow_log_le_self 2 h0'
    have hlt : len.val < 2 ^ (Nat.log 2 len.val + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hsv : step.val = 2 ^ Nat.log 2 len.val := by
      rw [step_post, x_post, Nat.one_shiftLeft]
      apply Nat.mod_eq_of_lt
      omega
    have hs0 : step.val ≠ 0 := by rw [hsv]; positivity
    refine ⟨by simp, ?_, by omega, Or.inr ⟨_, hsv⟩, by simp, by simp [span],
      by simp [prefixSum], by simp [prefixSum], Or.inl ?_⟩
    · simp only [Nat.sub_zero]; omega
    · simp only [span, hs0, ite_false, Nat.zero_add]
      rw [hsv, ← pow_succ']; omega

/-- For `x` below `2^w` whose lowest set bit is `2^k`, `x` and its two's complement share only
that bit. -/
theorem lowbit_nat {w x k : Nat} (hk : k < w) (hx : x < 2 ^ w) (h : x % 2 ^ (k + 1) = 2 ^ k) :
    x &&& ((2 ^ w - x) % 2 ^ w) = 2 ^ k := by
  obtain ⟨a, hxa⟩ : ∃ a, x = 2 ^ (k + 1) * a + 2 ^ k :=
    ⟨x / 2 ^ (k + 1), by have := Nat.div_add_mod x (2 ^ (k + 1)); rw [h] at this; omega⟩
  set n := w - (k + 1)
  have hw : 2 ^ w = 2 ^ (k + 1) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  have hpk : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
  have ha : a < 2 ^ n := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (k + 1))
    omega
  set b := 2 ^ n - (a + 1)
  have hab : a + b + 1 = 2 ^ n := by omega
  have hsum : 2 ^ (k + 1) * b + 2 ^ k + x = 2 ^ w := by
    rw [hw, ← hab, hxa, Nat.pow_succ]; ring
  have hmod : (2 ^ w - x) % 2 ^ w = 2 ^ (k + 1) * b + 2 ^ k := by
    rw [Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := k); omega)]; omega
  rw [hmod, hxa]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add a hpk, Nat.testBit_two_pow_mul_add b hpk]
  split
  · simp
  · rename_i hj
    rw [Nat.testBit_two_pow_sub_succ ha]
    have : k ≠ j := by omega
    cases a.testBit (j - (k + 1)) <;> simp [this]

/-- `i &&& -i` is the lowest set bit of `i`. -/
theorem lowbit_toNat {w : Nat} (i : BitVec w) (k : Nat) (hk : k < w)
    (hi : i.toNat % 2 ^ (k + 1) = 2 ^ k) : (i &&& -i).toNat = 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_neg]
  exact lowbit_nat hk i.isLt hi

/-- `lowest_bit` returns the lowest set bit. -/
theorem lowest_bit_spec (i : Std.Usize) (k : Nat) (hk : k < System.Platform.numBits)
    (hi : i.val % 2 ^ (k + 1) = 2 ^ k) :
    path.select.lowest_bit i ⦃ r => r.val = 2 ^ k ⦄ := by
  unfold path.select.lowest_bit
  simp only [core.num.Usize.wrapping_neg, bind_ok, WP.spec_ok]
  have hk' : k < UScalarTy.Usize.numBits := by simpa [UScalarTy.Usize_numBits_eq] using hk
  exact lowbit_toNat i.bv k hk' hi


open Classical in
/-- What holds before each pass of `remove`'s loop: `i` is the index of a block that holds weight
`p`, at a level no lower than the passes done, at most twice the weight count; and every entry
below `i` whose block holds `p` has had `wt` taken off. -/
def RemoveInv (t0 : List Nat) (n p wt st i : Nat) (t : List Nat) : Prop :=
  (∃ k q, q % 2 ^ (k + 1) = 0 ∧ i = q + 2 ^ k ∧ q ≤ p ∧ p < i ∧ st ≤ k) ∧ i ≤ 2 * n ∧
    t.length = t0.length ∧ ∀ j, t.getD j 0 = t0.getD j 0 - (if j < i ∧ Covers p j then wt else 0)

open Classical in
/-- Where `remove`'s loop ends: every entry whose block holds `p` has had `wt` taken off. -/
def RemoveDone (t0 : List Nat) (p wt : Nat) (t : List Nat) : Prop :=
  t.length = t0.length ∧ ∀ j, t.getD j 0 = t0.getD j 0 - (if Covers p j then wt else 0)

/-- Writing nothing back leaves a list as it was. -/
theorem set_opt_none {α : Type _} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => rfl
  | cons hd tl ih => simp only [List.set_opt]; split <;> simp [ih]

/-- Writing a value back is `List.set`. -/
theorem set_opt_some {α : Type _} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.set_opt]
    split
    · subst_vars; rfl
    · rename_i h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp [ih]

/-- One pass of `remove`'s loop keeps `RemoveInv`, or ends with `RemoveDone` once the index passes
the tree. -/
theorem remove_body_spec (f0 : path.select.Fenwick) (w : List Nat)
    (hinv : FenwickInv (vals f0.tree) w) (hn : w.length ≤ 65536) (p : Nat) (hp : p < w.length)
    (wt : Std.U64) (hwt : wt.val ≤ w.getD p 0) (iter : core.ops.range.Range Std.U32)
    (f : path.select.Fenwick) (i : Std.Usize) (hend : iter.end = core.num.Usize.BITS)
    (h : RemoveInv (vals f0.tree) w.length p wt.val iter.start.val i.val (vals f.tree)) :
    path.select.Fenwick.remove_loop.body wt iter f i ⦃ r =>
      match r with
      | .done y => RemoveDone (vals f0.tree) p wt.val (vals y.tree) ∧ y.total = f.total
      | .cont (iter', f', i') =>
          iter'.end = iter.end ∧ f'.total = f.total ∧
          RemoveInv (vals f0.tree) w.length p wt.val iter'.start.val i'.val (vals f'.tree) ∧
          iter'.end.val - iter'.start.val < iter.end.val - iter.start.val ⦄ := by
  unfold path.select.Fenwick.remove_loop.body
  have hbits := System.Platform.numBits_eq
  obtain ⟨⟨k, q, hq, hi, hqp, hpi, hsk⟩, h2n, hlen, hget⟩ := h
  have hlen0 : (vals f0.tree).length = w.length + 1 := hinv.1
  have hb32 := usize_bits_ge
  have hk17 : k ≤ 17 := by
    by_contra hc
    have : 2 ^ 18 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  step*
  rename_i hsome
  rw [hsome] at o_post
  have hlt : iter.start.val < iter.end.val := by
    split at o_post
    · assumption
    · simp at o_post
  simp only [hlt, ite_true] at o_post
  obtain ⟨_, hst1⟩ := o_post
  simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq]
  have hvl : f.tree.slice.val.length = w.length + 1 := by
    have := hlen.trans hlen0; simpa [vals, alloc.vec.Vec.val] using this
  rcases Nat.lt_or_ge i.val (w.length + 1) with hin | hin
  · have hg : f.tree.slice.val[i.val]? = some f.tree.slice.val[i.val] :=
      List.getElem?_eq_getElem (by omega)
    simp [hg]
    have hslot : (f.tree.slice.val[i.val]).val = (vals f0.tree).getD i.val 0 := by
      have := hget i.val
      simp only [lt_irrefl, false_and, ite_false, Nat.sub_zero] at this
      rw [← this]
      simp [vals, alloc.vec.Vec.val, List.getD_eq_getElem?_getD, hg]
    have hblock := hinv.2 k q hq (by omega)
    rw [← hi] at hblock
    have h1 := prefixSum_succ w p hp
    have h2 := prefixSum_mono w hqp
    have h3 := prefixSum_mono w (show p + 1 ≤ i.val by omega)
    have hge : wt.val ≤ (f.tree.slice.val[i.val]).val := by rw [hslot]; omega
    have hlb := lowest_bit_spec i k (by cases hbits <;> omega) (by rw [hi]; exact block_mod hq)
    step*
    refine ⟨o_post1, ?_, by rw [o_post1, hst1]; omega⟩
    have hpi' : p < q + 2 ^ k := hi ▸ hpi
    obtain ⟨k', q', hq', he, hkk, hq'p, hpi''⟩ := block_next hq hqp hpi'
    have hi2 : i2.val = q + 2 ^ k + 2 ^ k := by rw [i2_post, i1_post, hi]
    have hcov : Covers p i.val := ⟨k, q, hq, hi, hqp, hpi⟩
    have hv : vals { slice := f.tree.slice.set_opt i (some slot1) : alloc.vec.Vec Std.U64 } =
        (vals f.tree).set i.val slot1.val := by
      simp [vals, alloc.vec.Vec.val, Slice.set_opt_val_eq, set_opt_some, List.map_set]
    rw [hv]
    refine ⟨⟨k', q', hq', by rw [hi2]; exact he, hq'p, by omega, by omega⟩, by omega,
      by rw [List.length_set]; exact hlen, fun j => ?_⟩
    have hil : i.val < (vals f.tree).length := by rw [hlen, hlen0]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hji : i.val = j
    · subst hji
      simp only [ite_true, hil, Option.getD_some, slot1_post, hslot, hcov,
        show i.val < i2.val by omega, and_self]
    · simp only [hji, ite_false, ← List.getD_eq_getElem?_getD, hget j]
      have hgap : i.val < j → j < i2.val → ¬ Covers p j := fun h1 h2 =>
        block_gap hq hpi' (by omega) (by omega)
      split_ifs with ha hb hb
      · rfl
      · exact absurd ⟨by omega, ha.2⟩ hb
      · have hj : ¬ j < i.val := fun h => ha ⟨h, hb.2⟩
        exact absurd hb.2 (hgap (by omega) hb.1)
      · rfl
  · have hg : f.tree.slice.val[i.val]? = none := List.getElem?_eq_none (by omega)
    simp [hg]
    have hv :
        vals { slice := f.tree.slice.set_opt i none : alloc.vec.Vec Std.U64 } = vals f.tree := by
      simp [vals, alloc.vec.Vec.val, Slice.set_opt_val_eq, set_opt_none]
    rw [hv]
    refine ⟨hlen, fun j => ?_⟩
    rw [hget j]
    by_cases hj : j < w.length + 1
    · split_ifs with ha hb hb
      · rfl
      · exact absurd ha.2 hb
      · exact absurd ⟨by omega, hb⟩ ha
      · rfl
    · have h0 : (vals f0.tree).getD j 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [h0]; simp

/-- `remove`'s loop ends with `RemoveDone` and leaves the total alone. -/
theorem remove_loop_spec (f0 : path.select.Fenwick) (w : List Nat)
    (hinv : FenwickInv (vals f0.tree) w) (hn : w.length ≤ 65536) (p : Nat) (hp : p < w.length)
    (wt : Std.U64) (hwt : wt.val ≤ w.getD p 0) (iter : core.ops.range.Range Std.U32)
    (f : path.select.Fenwick) (i : Std.Usize) (hend : iter.end = core.num.Usize.BITS)
    (h : RemoveInv (vals f0.tree) w.length p wt.val iter.start.val i.val (vals f.tree)) :
    path.select.Fenwick.remove_loop iter f wt i ⦃ y =>
      RemoveDone (vals f0.tree) p wt.val (vals y.tree) ∧ y.total = f.total ⦄ := by
  unfold path.select.Fenwick.remove_loop
  apply loop.spec_decr_nat
    (fun (x : core.ops.range.Range Std.U32 × path.select.Fenwick × Std.Usize) =>
      x.1.end.val - x.1.start.val)
    (fun x => x.1.end = core.num.Usize.BITS ∧ x.2.1.total = f.total ∧
      RemoveInv (vals f0.tree) w.length p wt.val x.1.start.val x.2.2.val (vals x.2.1.tree))
  · rintro ⟨it, g, j⟩ ⟨he, ht, hi⟩
    apply WP.spec_mono (remove_body_spec f0 w hinv hn p hp wt hwt it g j he hi)
    intro res hr
    cases res with
    | done y => exact ⟨hr.1, hr.2.trans ht⟩
    | cont x =>
      obtain ⟨it', g', j'⟩ := x
      exact ⟨⟨hr.1.trans he, hr.2.1.trans ht, hr.2.2.1⟩, hr.2.2.2⟩
  · exact ⟨hend, rfl, h⟩

/-- `remove` takes `weight` off weight `position`: for a tree that holds the Fenwick invariant over
`w` and a total equal to `w`'s sum, the tree after it holds the invariant over the lowered weights
and its total is their sum. -/
theorem remove_spec (f : path.select.Fenwick) (position : Std.Usize) (weight : Std.U64)
    (w : List Nat) (hinv : FenwickInv (vals f.tree) w) (hn : w.length ≤ 65536)
    (hp : position.val < w.length) (hwt : weight.val ≤ w.getD position.val 0)
    (htot : f.total.val = w.sum) :
    path.select.Fenwick.remove f position weight ⦃ f' =>
      FenwickInv (vals f'.tree) (lowered w position.val weight.val) ∧
        f'.total.val = (lowered w position.val weight.val).sum ⦄ := by
  unfold path.select.Fenwick.remove
  have hlen0 : (vals f.tree).length = w.length + 1 := hinv.1
  obtain ⟨k, q, hq, he⟩ := block_decompose (position.val + 1) (by omega)
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  step*
  have hl := remove_loop_spec f w hinv hn position.val hp weight hwt
    { start := 0#u32, «end» := core.num.Usize.BITS } f i rfl ⟨⟨k, q, hq,
      by rw [i_post]; exact he, by omega, by omega, by scalar_tac⟩, by omega, rfl, fun j => by
        split_ifs with hc
        · exfalso; obtain ⟨_, _, _, _, _, hpj⟩ := hc.2; omega
        · rfl⟩
  step with hl as ⟨f', hf, hft⟩
  obtain ⟨hfl, hfg⟩ := hf
  have hs := prefixSum_lowered w hp hwt w.length
  rw [prefixSum_length _ (le_refl _), prefixSum_length _ (by simp [lowered])] at hs
  have hge := prefixSum_ge_weight w hp (x := w.length) hp
  rw [prefixSum_length _ (le_refl _)] at hge
  step*
  refine ⟨fenwickInv_lowered hinv hp hwt hfl hfg, ?_⟩
  simp only [i1_post, hft, htot, hs, hp, ite_true]

end AnonRpcTor.Proofs
