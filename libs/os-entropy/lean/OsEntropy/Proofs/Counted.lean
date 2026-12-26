/-
`until_full` (src/policy.rs), the loop of Linux's and Android's `getrandom` and of the
`/dev/urandom` reads, proved on the extracted code for every buffer length, every call budget and
every system that meets `CountedReturns`.
-/
module
public import OsEntropy.Proofs.Chunked
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace os_entropy

/-- The model of a counted read, an opaque external (`getrandom` or `read` on `/dev/urandom`): it
returns, with an answer, and hands back a buffer of the length it was given. The answer is not
trusted: a count larger than the buffer is a lie the loop must catch. Kani's
`getrandom_gets_a_writable_buffer` shows the syscall is given exactly that many writable bytes. -/
def CountedReturns {C : Type _} (R : policy.counted.Counted C) : Prop :=
  ∀ (c : C) (x : Slice Std.U8), ∃ (r : core.result.Result Std.Usize Std.I32) (c' : C)
    (out : Slice Std.U8), R.read c x = ok (r, c', out) ∧ out.val.length = x.val.length

theorem CountedReturns.spec {C : Type _} {R : policy.counted.Counted C} (hR : CountedReturns R)
    (c : C) (x : Slice Std.U8) :
    R.read c x ⦃ r c' out => R.read c x = ok (r, c', out) ∧ out.val.length = x.val.length ⦄ := by
  obtain ⟨r, c', out, h, hl⟩ := hR c x
  rw [h, WP.spec_ok]
  exact ⟨rfl, hl⟩

/-- What a fill of the unfilled bytes `rest` from the counted read `R`, with at most `n` more
calls, does from the state `c`. Each call gets all of `rest`. A call that answers `Ok w` with
`w ≤ rest.length` keeps its first `w` bytes and the fill goes on with the rest of its output; one
that claims more than it was given ends the fill with `Failed 0`; `EINTR` (4) is retried; any other
code ends the fill with that code. The fill is `Ok` only when nothing is left, and `Exhausted` when
the calls run out first. -/
inductive FullRun {C : Type _} (R : policy.counted.Counted C) :
    Nat → C → List Std.U8 → core.result.Result Unit EntropyError → C → List Std.U8 → Prop
  | full (n : Nat) (c : C) : FullRun R n c [] (.Ok ()) c []
  | exhausted (c : C) (rest : List Std.U8) (hrest : rest ≠ []) :
      FullRun R 0 c rest (.Err .Exhausted) c rest
  | wrote (n : Nat) (c c' c'' : C) (rest after : List Std.U8) (h : rest.length ≤ Usize.max)
      (out : Slice Std.U8) (w : Std.Usize) (r : core.result.Result Unit EntropyError)
      (hrest : rest ≠ [])
      (hcall : R.read c (Slice.from rest h) = ok (.Ok w, c', out)) (hw : w.val ≤ rest.length)
      (hnext : FullRun R n c' (out.val.drop w.val) r c'' after) :
      FullRun R (n + 1) c rest r c'' (out.val.take w.val ++ after)
  | lied (n : Nat) (c c' : C) (rest : List Std.U8) (h : rest.length ≤ Usize.max)
      (out : Slice Std.U8) (w : Std.Usize) (hrest : rest ≠ [])
      (hcall : R.read c (Slice.from rest h) = ok (.Ok w, c', out)) (hw : rest.length < w.val) :
      FullRun R (n + 1) c rest (.Err (.Failed 0#i32)) c' out.val
  | interrupted (n : Nat) (c c' c'' : C) (rest after : List Std.U8) (h : rest.length ≤ Usize.max)
      (out : Slice Std.U8) (r : core.result.Result Unit EntropyError) (hrest : rest ≠ [])
      (hcall : R.read c (Slice.from rest h) = ok (.Err 4#i32, c', out))
      (hnext : FullRun R n c' out.val r c'' after) :
      FullRun R (n + 1) c rest r c'' after
  | failed (n : Nat) (c c' : C) (rest : List Std.U8) (h : rest.length ≤ Usize.max)
      (out : Slice Std.U8) (code : Std.I32) (hrest : rest ≠ [])
      (hcall : R.read c (Slice.from rest h) = ok (.Err code, c', out)) (hcode : code ≠ 4#i32) :
      FullRun R (n + 1) c rest (.Err (.Failed code)) c' out.val

/-- The relation the loop keeps from a state `(b, c, filled, made)` to its result. -/
def FullFrom {C : Type _} (R : policy.counted.Counted C) (calls : Nat)
    (x : Slice Std.U8 × C × Std.Usize × Std.Usize)
    (y : core.result.Result Unit EntropyError × Slice Std.U8 × C) : Prop :=
  y.2.1.val.length = x.1.val.length ∧ y.2.1.val.take x.2.2.1.val = x.1.val.take x.2.2.1.val ∧
    FullRun R (calls - x.2.2.2.val) x.2.1 (x.1.val.drop x.2.2.1.val) y.1 y.2.2
      (y.2.1.val.drop x.2.2.1.val)

theorem slice_to_end {α : Type _} (l : List α) (s : Nat) :
    List.slice s l.length l = l.drop s := by
  rw [List.slice, List.take_of_length_le (by simp)]

theorem until_full_loop_step {C : Type _} (R : policy.counted.Counted C) (hR : CountedReturns R)
    (calls length : Std.Usize) (x : Slice Std.U8 × C × Std.Usize × Std.Usize)
    (hx : x.1.val.length = length.val ∧ x.2.2.1.val ≤ length.val) :
    policy.counted.until_full_loop.body R calls length x.1 x.2.1 x.2.2.1 x.2.2.2 ⦃ c =>
      Steps (fun x => x.1.val.length = length.val ∧ x.2.2.1.val ≤ length.val)
        (fun x => calls.val - x.2.2.2.val) (FullFrom R calls.val) x c ⦄ := by
  obtain ⟨b, c, f, m⟩ := x
  obtain ⟨hb, hf⟩ := hx
  simp only at hb hf ⊢
  unfold policy.counted.until_full_loop.body
  by_cases hm : m < calls
  · have hm' : m.val < calls.val := hm
    have hn : calls.val - m.val = (calls.val - (m.val + 1)) + 1 := by omega
    simp only [hm, ite_true]
    by_cases hfl : f = length
    · have : f.val = length.val := by rw [hfl]
      simp only [hfl, ite_true, WP.spec_ok, Steps]
      refine ⟨rfl, rfl, ?_⟩
      simp only
      rw [List.drop_eq_nil_of_le (by omega)]
      exact FullRun.full _ c
    have hfl' : f.val < length.val := by
      have : f.val ≠ length.val := fun h => hfl (by scalar_tac)
      omega
    simp only [hfl, ite_false]
    step with range_get_mut_spec b f length hf (by omega) as ⟨o, back, rest, ho, hrv, hback⟩
    rw [ho]
    simp only
    step with hR.spec c rest as ⟨r, c', out, hcall, hlen⟩
    have hrl : rest.val.length = length.val - f.val := by
      rw [hrv, List.slice_length]; omega
    have hout : out.val.length = length.val - f.val := by rw [hlen, hrl]
    have heb : length.val ≤ b.val.length := by omega
    obtain ⟨-, hb1len, hb1take, hb1drop, -, -⟩ :=
      chunk_split b.val out.val f.val length.val hf heb hout
    have hbk : (back (some out)).val = b.val.setSlice! f.val out.val := hback out hout
    have hend : b.val.drop length.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hend, List.append_nil] at hb1drop
    have hrestv : rest.val = b.val.drop f.val := by rw [hrv, ← hb, slice_to_end]
    have hne : b.val.drop f.val ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hrest : rest = Slice.from (b.val.drop f.val) (by rw [← hrestv]; simp) := by
      apply Slice.ext; rw [Slice.from_val, hrestv]
    rw [hrest] at hcall
    cases r with
    | Ok w =>
      simp only
      step as ⟨i, hi⟩
      by_cases hw : w > i
      · have hw' : length.val - f.val < w.val := by have : i.val < w.val := hw; omega
        simp only [hw, ite_true, WP.spec_ok, Steps, FullFrom, hbk]
        refine ⟨by rw [hb1len], hb1take, ?_⟩
        rw [hb1drop, hn]
        exact FullRun.lied _ c c' _ _ out w hne hcall (by simp; omega)
      · have hw' : w.val ≤ length.val - f.val := by have : ¬ i.val < w.val := hw; omega
        simp only [hw, ite_false]
        step as ⟨f1, hf1⟩
        step as ⟨m1, hm1⟩
        simp only [Steps]
        refine ⟨⟨by rw [hbk, hb1len, hb], by omega⟩, by omega, ?_⟩
        rintro ⟨r', b', c''⟩ ⟨hl, ht, hrun⟩
        simp only [FullFrom, hbk] at hl ht hrun ⊢
        refine ⟨by rw [hl, hb1len], ?_, ?_⟩
        · have := congrArg (List.take f.val) ht
          simp only [List.take_take, min_eq_left (show f.val ≤ f1.val by omega)] at this
          rwa [hb1take] at this
        · -- The bytes from `f` are the call's first `w`, then what the rest of the loop left.
          have hsplit : b'.val.drop f.val = out.val.take w.val ++ b'.val.drop f1.val := by
            have hd : (b'.val.take f1.val).drop f.val = out.val.take w.val := by
              rw [ht, List.drop_take, hb1drop]; congr 1; omega
            conv => lhs; rw [← List.take_append_drop f1.val b'.val]
            rw [List.drop_append_of_le_length (by simp; omega), hd]
          rw [hsplit, hn]
          have hnext : (b.val.setSlice! f.val out.val).drop f1.val = out.val.drop w.val := by
            rw [show f1.val = f.val + w.val by omega, ← List.drop_drop, hb1drop]
          rw [hnext, hm1] at hrun
          exact FullRun.wrote _ c c' c'' _ _ _ out w r' hne hcall (by simp; omega) hrun
    | Err code =>
      simp only
      by_cases hc : code != policy.counted.EINTR
      · have hc' : code ≠ 4#i32 := by
          simp only [bne_iff_ne, ne_eq] at hc
          unfold policy.counted.EINTR at hc; exact hc
        simp only [hc, ite_true, WP.spec_ok, Steps, FullFrom, hbk]
        refine ⟨by rw [hb1len], hb1take, ?_⟩
        rw [hb1drop, hn]
        exact FullRun.failed _ c c' _ _ out code hne hcall hc'
      · have hc' : code = 4#i32 := by
          simp only [bne_iff_ne, ne_eq] at hc
          unfold policy.counted.EINTR at hc; exact Decidable.of_not_not hc
        simp only [hc, Bool.false_eq_true, ite_false]
        step as ⟨m1, hm1⟩
        simp only [Steps]
        refine ⟨⟨by rw [hbk, hb1len, hb], by omega⟩, by omega, ?_⟩
        rintro ⟨r', b', c''⟩ ⟨hl, ht, hrun⟩
        simp only [FullFrom, hbk] at hl ht hrun ⊢
        refine ⟨by rw [hl, hb1len], by rw [ht, hb1take], ?_⟩
        rw [hb1drop, hm1] at hrun
        rw [hn]
        subst hc'
        exact FullRun.interrupted _ c c' c'' _ _ _ out r' hne hcall hrun
  · have hm' : calls.val ≤ m.val := by have : ¬ m.val < calls.val := hm; omega
    have hn : calls.val - m.val = 0 := by omega
    simp only [hm, ite_false]
    by_cases hfl : f = length
    · have : f.val = length.val := by rw [hfl]
      simp only [hfl, ite_true, WP.spec_ok, Steps]
      refine ⟨rfl, rfl, ?_⟩
      simp only
      rw [List.drop_eq_nil_of_le (by omega)]
      exact FullRun.full _ c
    · have hfl' : f.val < length.val := by
        have : f.val ≠ length.val := fun h => hfl (by scalar_tac)
        omega
      simp only [hfl, ite_false, WP.spec_ok, Steps]
      refine ⟨rfl, rfl, ?_⟩
      simp only [hn]
      refine FullRun.exhausted c _ ?_
      intro h; have := congrArg List.length h; simp at this; omega

/-- `until_full` returns for every buffer and every call budget, keeps the buffer's length, and
does what `FullRun` says with at most `calls` calls. -/
theorem until_full_spec {C : Type _} (R : policy.counted.Counted C) (hR : CountedReturns R)
    (bytes : Slice Std.U8) (calls : Std.Usize) (c : C) :
    policy.counted.until_full R bytes calls c ⦃ r b' c' =>
      b'.val.length = bytes.val.length ∧ FullRun R calls.val c bytes.val r c' b'.val ⦄ := by
  unfold policy.counted.until_full policy.counted.until_full_loop
  have hrun := loop_run
    (fun x => policy.counted.until_full_loop.body R calls (Slice.len bytes) x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => calls.val - x.2.2.2.val)
    (fun x => x.1.val.length = (Slice.len bytes).val ∧ x.2.2.1.val ≤ (Slice.len bytes).val)
    (FullFrom R calls.val)
    (fun x hx => until_full_loop_step R hR calls (Slice.len bytes) x hx)
    (bytes, c, 0#usize, 0#usize) ⟨by simp, by simp⟩
  apply WP.spec_mono hrun
  rintro ⟨r, b', c'⟩ ⟨hl, -, hc⟩
  simp only at hl hc
  exact ⟨hl, by simpa using hc⟩

/-- A `FullRun` fails only with `Exhausted` or a call's code. -/
theorem FullRun.err_cases {C : Type _} {R : policy.counted.Counted C} {n : Nat} {c c' : C}
    {rest out : List Std.U8} {e : EntropyError} (h : FullRun R n c rest (.Err e) c' out) :
    e = .Exhausted ∨ ∃ code, e = .Failed code := by
  generalize hr : (core.result.Result.Err e : core.result.Result Unit EntropyError) = r at h
  induction h with
  | full => cases hr
  | exhausted => cases hr; exact Or.inl rfl
  | wrote _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hr
  | lied => cases hr; exact Or.inr ⟨_, rfl⟩
  | interrupted _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hr
  | failed => cases hr; exact Or.inr ⟨_, rfl⟩

end os_entropy
