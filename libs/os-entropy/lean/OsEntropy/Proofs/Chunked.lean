/-
`chunked` (src/policy.rs), the loop of macOS's `getentropy` (chunks of at most 256 bytes) and of
the web host's `crypto.getRandomValues` (at most 65,536), proved on the extracted code for every
buffer length and every system that meets `WholeReturns`.
-/
module
public import OsEntropy.Proofs.Basic
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace os_entropy

/-- The model of a system's whole-chunk call, an opaque external: it returns, with an answer, and
hands back a buffer of the length it was given. Kani's harnesses in src/proofs.rs show that each
declaration is given exactly that many writable bytes. -/
def WholeReturns {C : Type _} (W : policy.Whole C) : Prop :=
  ∀ (c : C) (x : Slice Std.U8), ∃ (r : core.result.Result Unit Std.I32) (c' : C) (out : Slice Std.U8),
    W.fill c x = ok (r, c', out) ∧ out.val.length = x.val.length

/-- What a fill of `bytes` from the call `W`, in chunks of at most `limit` bytes, does from the
state `c`: it gives each call the next `min limit rest` bytes, nonempty, in order, and either every
call answers `Ok`, the result is `Ok` and the buffer is the calls' outputs end to end, or the first
call that answers `Err code` ends the fill with `Failed code` and makes no further call. -/
inductive ChunkRun {C : Type _} (W : policy.Whole C) (limit : Nat) :
    C → List Std.U8 → core.result.Result Unit EntropyError → C → List Std.U8 → Prop
  | empty (c : C) : ChunkRun W limit c [] (.Ok ()) c []
  | failed (c c' : C) (chunk rest : List Std.U8) (h : chunk.length ≤ Usize.max)
      (out : Slice Std.U8) (code : Std.I32)
      (hsize : 0 < chunk.length ∧ chunk.length = min limit (chunk.length + rest.length))
      (hcall : W.fill c (Slice.from chunk h) = ok (.Err code, c', out)) :
      ChunkRun W limit c (chunk ++ rest) (.Err (.Failed code)) c' (out.val ++ rest)
  | filled (c c' c'' : C) (chunk rest after : List Std.U8) (h : chunk.length ≤ Usize.max)
      (out : Slice Std.U8) (r : core.result.Result Unit EntropyError)
      (hsize : 0 < chunk.length ∧ chunk.length = min limit (chunk.length + rest.length))
      (hcall : W.fill c (Slice.from chunk h) = ok (.Ok (), c', out))
      (hrest : ChunkRun W limit c' rest r c'' after) :
      ChunkRun W limit c (chunk ++ rest) r c'' (out.val ++ after)

/-- The relation the loop keeps from a state `(b, c, s)` to its result: the length and the bytes
before `s` stay, and the rest is a `ChunkRun`. -/
def ChunkedFrom {C : Type _} (W : policy.Whole C) (limit : Nat)
    (x : Slice Std.U8 × C × Std.Usize)
    (y : core.result.Result Unit EntropyError × Slice Std.U8 × C) : Prop :=
  y.2.1.val.length = x.1.val.length ∧ y.2.1.val.take x.2.2.val = x.1.val.take x.2.2.val ∧
    ChunkRun W limit x.2.1 (x.1.val.drop x.2.2.val) y.1 y.2.2 (y.2.1.val.drop x.2.2.val)

/-- A call that meets the model answers, with the buffer's length kept. -/
theorem WholeReturns.spec {C : Type _} {W : policy.Whole C} (hW : WholeReturns W) (c : C)
    (x : Slice Std.U8) :
    W.fill c x ⦃ r c' out => W.fill c x = ok (r, c', out) ∧ out.val.length = x.val.length ⦄ := by
  obtain ⟨r, c', out, h, hl⟩ := hW c x
  rw [h, WP.spec_ok]
  exact ⟨rfl, hl⟩

/-- The chunk's end: all that is left when it is less than `limit`, else `limit` more. -/
theorem chunk_end_spec (s length limit i : Std.Usize) (hs : s.val < length.val)
    (hi : i.val = length.val - s.val) :
    (if i < limit then ok length else s + limit) ⦃ e =>
      e.val = s.val + min limit.val (length.val - s.val) ⦄ := by
  by_cases hil : i < limit
  · have : i.val < limit.val := hil
    rw [ite_eq_left_of_eq_true _ _ (eq_true hil), WP.spec_ok]
    omega
  · have : ¬ i.val < limit.val := hil
    rw [ite_eq_right_of_eq_false _ _ (eq_false hil)]
    apply WP.spec_mono (Usize.add_spec (x := s) (y := limit) (by scalar_tac))
    intro e he
    omega

/-- The list facts of one pass: the buffer is the bytes before `s`, the chunk and the rest, and the
write-back puts `out` in the chunk's place. -/
theorem chunk_split (l out : List Std.U8) (s e : Nat) (hse : s ≤ e) (hel : e ≤ l.length)
    (hout : out.length = e - s) :
    l.drop s = List.slice s e l ++ l.drop e ∧
    (l.setSlice! s out).length = l.length ∧
    (l.setSlice! s out).take s = l.take s ∧
    (l.setSlice! s out).drop s = out ++ l.drop e ∧
    (l.setSlice! s out).take e = l.take s ++ out ∧
    (l.setSlice! s out).drop e = l.drop e := by
  have hfits : s + out.length ≤ l.length := by omega
  have hb1 : l.setSlice! s out = l.take s ++ out ++ l.drop e := by
    rw [setSlice_fits _ _ _ hfits]; congr 2; omega
  have hts : (l.take s).length = s := by simp; omega
  refine ⟨?_, List.length_setSlice! _ _ _, ?_, ?_, ?_, ?_⟩
  · have hde : l.drop e = (l.drop s).drop (e - s) := by
      rw [List.drop_drop]; congr 1; omega
    rw [List.slice, hde, List.take_append_drop]
  · rw [hb1, List.append_assoc, List.take_left' hts]
  · rw [hb1, List.append_assoc, List.drop_left' hts]
  · rw [hb1, List.take_left' (by rw [List.length_append, hts]; omega)]
  · rw [hb1, List.drop_left' (by rw [List.length_append, hts]; omega)]

theorem chunked_loop_step {C : Type _} (W : policy.Whole C) (hW : WholeReturns W)
    (limit length : Std.Usize) (hlimit : 0 < limit.val) (x : Slice Std.U8 × C × Std.Usize)
    (hx : x.1.val.length = length.val ∧ x.2.2.val ≤ length.val) :
    policy.chunked_loop.body W limit length x.1 x.2.1 x.2.2 ⦃ c =>
      Steps (fun x => x.1.val.length = length.val ∧ x.2.2.val ≤ length.val)
        (fun x => length.val - x.2.2.val) (ChunkedFrom W limit.val) x c ⦄ := by
  obtain ⟨b, c, s⟩ := x
  obtain ⟨hb, hs⟩ := hx
  simp only at hb hs ⊢
  unfold policy.chunked_loop.body
  by_cases hlt : s < length
  · have hlt' : s.val < length.val := hlt
    simp only [hlt, ite_true]
    step as ⟨i, hi⟩
    step with chunk_end_spec s length limit i hlt' (by omega) as ⟨e, hev⟩
    have hse : s.val ≤ e.val := by omega
    have heb : e.val ≤ b.val.length := by omega
    step with range_get_mut_spec b s e hse heb as ⟨o, back, chunk, ho, hcv, hback⟩
    rw [ho]
    simp only
    step with hW.spec c chunk as ⟨r, c', out, hcall, hlen⟩
    have hclen : chunk.val.length = e.val - s.val := by
      rw [hcv, List.slice_length]; omega
    have hout : out.val.length = e.val - s.val := by rw [hlen, hclen]
    obtain ⟨hdrop, hb1len, hb1take, hb1drop, hb1takee, hb1drope⟩ :=
      chunk_split b.val out.val s.val e.val hse heb hout
    have hbk : (back (some out)).val = b.val.setSlice! s.val out.val := hback out hout
    have hchunk : chunk = Slice.from (List.slice s.val e.val b.val) (by rw [← hcv]; simp) := by
      apply Slice.ext; rw [Slice.from_val, hcv]
    have hsize : 0 < (List.slice s.val e.val b.val).length ∧
        (List.slice s.val e.val b.val).length =
          min limit.val ((List.slice s.val e.val b.val).length + (b.val.drop e.val).length) := by
      rw [← hcv, hclen, List.length_drop]; constructor <;> omega
    rw [hchunk] at hcall
    cases r with
    | Ok a =>
      simp only [WP.spec_ok, Steps]
      refine ⟨⟨by rw [hbk, hb1len, hb], by omega⟩, by omega, ?_⟩
      rintro ⟨r', b', c''⟩ ⟨hl, ht, hrun⟩
      simp only [hbk] at hl ht hrun ⊢
      refine ⟨by rw [hl, hb1len], ?_, ?_⟩
      · have := congrArg (List.take s.val) ht
        rwa [List.take_take, List.take_take, min_eq_left hse, hb1take] at this
      · have hsplit : b'.val.drop s.val = out.val ++ b'.val.drop e.val := by
          have hlen' : (b'.val.take e.val).length = e.val := by
            rw [List.length_take]; omega
          conv => lhs; rw [← List.take_append_drop e.val b'.val]
          rw [List.drop_append_of_le_length (by omega), ht, hb1takee,
            List.drop_left' (by simp; omega)]
        rw [hdrop, hsplit]
        rw [hb1drope] at hrun
        cases a
        exact ChunkRun.filled c c' c'' _ _ _ _ out r' hsize hcall hrun
    | Err code =>
      simp only [WP.spec_ok, Steps]
      refine ⟨by rw [hbk, hb1len], by rw [hbk, hb1take], ?_⟩
      simp only [hbk]
      rw [hdrop, hb1drop]
      exact ChunkRun.failed c c' _ _ _ out code hsize hcall
  · have hge : length.val ≤ s.val := by
      have : ¬ s.val < length.val := hlt
      omega
    simp only [hlt, ite_false, WP.spec_ok, Steps]
    refine ⟨rfl, rfl, ?_⟩
    simp only
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ChunkRun.empty c

/-- `chunked` returns for every buffer and every `limit > 0`, keeps the buffer's length, and does
what `ChunkRun` says: each call gets the next chunk of `min limit rest` bytes, the result is `Ok`
only when every call answered `Ok` and the buffer then holds their outputs end to end, and the
first call that fails ends the fill with its code. -/
theorem chunked_spec {C : Type _} (W : policy.Whole C) (hW : WholeReturns W)
    (bytes : Slice Std.U8) (limit : Std.Usize) (c : C) (hlimit : 0 < limit.val) :
    policy.chunked W bytes limit c ⦃ r b' c' =>
      b'.val.length = bytes.val.length ∧ ChunkRun W limit.val c bytes.val r c' b'.val ⦄ := by
  unfold policy.chunked policy.chunked_loop
  step
  have hrun := loop_run (fun x => policy.chunked_loop.body W limit (Slice.len bytes) x.1 x.2.1 x.2.2)
    (fun x => (Slice.len bytes).val - x.2.2.val)
    (fun x => x.1.val.length = (Slice.len bytes).val ∧ x.2.2.val ≤ (Slice.len bytes).val)
    (ChunkedFrom W limit.val)
    (fun x hx => chunked_loop_step W hW limit (Slice.len bytes) hlimit x hx)
    (bytes, c, 0#usize) ⟨by simp, by simp⟩
  apply WP.spec_mono hrun
  rintro ⟨r, b', c'⟩ ⟨hl, -, hc⟩
  simp only at hl hc
  exact ⟨hl, hc⟩

/-- A fill from macOS's `getentropy` gives no call more than 256 bytes. -/
theorem getentropy_max_val : policy.GETENTROPY_MAX.val = 256 := by
  unfold policy.GETENTROPY_MAX; rfl

/-- A fill from the web host's `crypto.getRandomValues` gives no call more than 65,536 bytes. -/
theorem get_random_values_max_val : policy.GET_RANDOM_VALUES_MAX.val = 65536 := by
  unfold policy.GET_RANDOM_VALUES_MAX; rfl

/-- A `ChunkRun` fails only with a call's own code, never `Exhausted` or `Unsupported`. -/
theorem ChunkRun.err_failed {C : Type _} {W : policy.Whole C} {limit : Nat} {c : C}
    {bytes : List Std.U8} {e : EntropyError} {c' : C} {out : List Std.U8}
    (h : ChunkRun W limit c bytes (.Err e) c' out) :
    ∃ (c₀ : C) (x o : Slice Std.U8) (code : Std.I32),
      W.fill c₀ x = ok (.Err code, c', o) ∧ e = .Failed code := by
  generalize hr : (core.result.Result.Err e : core.result.Result Unit EntropyError) = r at h
  induction h with
  | empty => cases hr
  | failed c c' chunk rest hc out code _ hcall =>
    cases hr; exact ⟨c, _, out, code, hcall, rfl⟩
  | filled _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hr

end os_entropy
