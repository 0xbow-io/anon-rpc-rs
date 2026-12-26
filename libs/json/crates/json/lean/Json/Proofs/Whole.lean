/-
`from_slice`, proved end to end on the extracted code: where it answers `Ok`, the bytes are a JSON
text of RFC 8259, and the decoder's relation holds of the value it denotes and the answer.
-/
module
public import Json.Proofs.Unsigned
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- Section 2: `JSON-text = ws value ws`, and the value it denotes. -/
def Document (b : Text) (j : JVal) : Prop := ∃ w v u, b = w ++ v ++ u ∧ Ws w ∧ Den v j ∧ Ws u

/-- `decode_whole` reads one value and then only space. -/
theorem decode_whole_sound {T : Type} (DI : de.Decode T) {R : JVal → T → Prop}
    (hT : DecodeSound DI.decode R) {p0 p1 : Parser} {y : T} (r0 : Ready p0)
    (hdw : decode_whole DI p0 = ok (.Ok y, p1)) : ∃ j, Document (rest p0.src p0.pos) j ∧ R j y := by
  unfold decode_whole at hdw
  obtain ⟨⟨r, p2⟩, hd, hdw⟩ := bind_eq_ok hdw
  simp only [uncurry_apply_pair] at hdw
  cases r with
  | Err er => rw [branch_err, bind_ok] at hdw; simp [residual_error] at hdw
  | Ok val =>
    rw [branch_ok, bind_ok] at hdw
    obtain ⟨⟨r1, p3⟩, hf, hdw⟩ := bind_eq_ok hdw
    simp only [uncurry_apply_pair] at hdw
    cases r1 with
    | Err er => rw [branch_err, bind_ok] at hdw; simp [residual_error] at hdw
    | Ok u =>
      rw [branch_ok, bind_ok] at hdw
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hdw
      obtain ⟨rfl, -⟩ := hdw
      obtain ⟨hsrc, hpl, w, v, j, hs, hws, hden, hR⟩ := hT p0 val p2 r0 hd
      have hu := finish_ok (by rw [hsrc]; exact r0.1) hpl.1 hf
      rw [hsrc] at hu
      exact ⟨j, ⟨w, v, _, by rw [hs.1, List.append_assoc], hws, hden, hu⟩, hR⟩

/-- **`from_slice`.** For a decoder that reads what `R` relates and has no whole-text shortcut, an
`Ok` from `from_slice` means the bytes are a JSON text whose value `R` relates to the answer. -/
theorem from_slice_sound {T : Type} (DI : de.Decode T) {R : JVal → T → Prop}
    (hT : DecodeSound DI.decode R) (hw : ∀ s, DI.decode_text_whole s = ok none)
    {bytes : Slice Std.U8} {x : T} (fits : Fits bytes) (h : from_slice DI bytes = ok (.Ok x)) :
    ∃ j, Document bytes.val j ∧ R j x := by
  unfold from_slice core.str.converts.from_utf8 at h
  split at h
  · rename_i hval
    have hv : utf8.Valid bytes.val := ByteArray.validateUTF8_eq_true_iff.mp hval
    rw [bind_ok] at h
    simp only at h
    unfold from_str at h
    rw [hw, bind_ok] at h
    simp only at h
    unfold parse_str at h
    simp only [read.Parser.new, alloc.string.String.new, value.decode.Pools.new, bind_ok] at h
    obtain ⟨⟨dec, p1⟩, hdw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, read.Parser.release, bind_ok] at h
    cases dec with
    | Err e =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      simp at h
    | Ok y =>
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      subst h
      exact decode_whole_sound DI hT ⟨fits, hv, by simp, ⟨_, _, rfl⟩, rfl, rfl, rfl⟩ hdw
  · rw [bind_ok] at h
    simp only at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp at h

end json.read
