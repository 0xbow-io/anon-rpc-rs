/-
`read`: the status line and the field lines from the start of a buffer, as `Spec.Head.readHead`
reads them, before the names are lowercased.
-/
import Http1.Proofs.Head.Lines
open Aeneas Aeneas.Std Result
open Http1.Head

namespace http1.HeadProof

/-- What `read` gives, against the specification's head `R`: the names are not yet lowercased. -/
def ReadOut (s : Slice Std.U8)
    (out : core.result.Result (Std.U8 × Std.U16 × Std.Usize × Std.Usize) head.Stop ×
      Array head.Field 100#usize) (R : Except Stop Parsed) : Prop :=
  match out.1, R with
  | .Ok (m, st, taken, n), .ok P => m.val = P.minor ∧ st.val = P.status ∧ taken.val = P.used ∧
      n.val ≤ 100 ∧ (kept s out.2 n.val).map (fun p => (p.1.map lower, p.2)) = P.fields ∧
      ChainTo 0 (out.2.val.take n.val) taken.val ∧ taken.val ≤ s.length
  | .Err st, .error st' => st = stopOf st'
  | _, _ => False

theorem read_spec (s : Slice Std.U8) (hs : s.length ≤ 65536) (fields : Array head.Field 100#usize) :
    head.read s fields ⦃ out => ReadOut s out (readHead (vals s.val)) ⦄ := by
  unfold head.read
  have hc0 : Ok ⟨s, 0#usize⟩ := by show 0 ≤ _; omega
  have hr0 : rest ⟨s, 0#usize⟩ = vals s.val := by simp [rest]
  step with status_line_spec ⟨s, 0#usize⟩ hc0 as ⟨r, c1, h1⟩
  rw [hr0] at h1
  unfold readHead
  cases r with
  | Err st =>
    obtain ⟨s', hF, hs'⟩ := agrees_err h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
    rw [hF]
    simp [ReadOut, hs']
  | Ok x =>
    obtain ⟨m, st⟩ := x
    obtain ⟨hF, hb1, hc1⟩ := agrees_ok h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hF]
    simp only [head.Cursor.headers]
    have hsl : c1.bytes = s := hb1
    have hinv : LinesInv s (fieldLines (rest c1)) (s, c1.at, fields, 0#usize) := by
      refine ⟨rfl, by rw [← hsl]; exact hc1, by simp, ?_, ?_⟩
      · simp [ChainTo]
      · simp [fieldLines, kept, rest, hsl]
    rw [hsl]
    step with headers_loop_spec s hs c1.at fields 0#usize _ hinv as ⟨r2, c2, f2, h2⟩
    cases r2 with
    | Err st2 =>
      simp only [LinesOut] at h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq, WP.spec_ok]
      cases hG : fieldLines (rest c1) with
      | ok p => rw [hG] at h2; obtain ⟨_, _⟩ := p; simp at h2
      | error e => rw [hG] at h2; simp [ReadOut, h2]
    | Ok n =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases hG : fieldLines (rest c1) with
      | error e => rw [hG] at h2; simp [LinesOut] at h2
      | ok p =>
        obtain ⟨fs, t⟩ := p
        rw [hG] at h2
        simp only [LinesOut] at h2
        obtain ⟨hn, hk, hch, hb2, hl2, hr2⟩ := h2
        simp only
        split
        · rename_i hlt
          have : st.val < statusMin := by simp [statusMin]; scalar_tac
          simp [this, WP.spec_ok, ReadOut, stopOf, errOf]
        · rename_i hlt
          have : ¬ st.val < statusMin := by simp [statusMin]; scalar_tac
          simp only [this, ↓reduceIte, WP.spec_ok, ReadOut]
          refine ⟨trivial, trivial, ?_, hn, by rw [hk], hch, hl2⟩
          rw [← hr2, rest_length (c := c2)
            (by show c2.at.val ≤ c2.bytes.length; rw [hb2]; exact hl2)]
          have := hl2
          simp only [Slice.length] at this
          simp [vals, Slice.length, hb2]
          omega

end http1.HeadProof
