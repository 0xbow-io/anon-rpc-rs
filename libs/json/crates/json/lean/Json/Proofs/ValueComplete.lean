/-
Completeness of `from_slice::<Value>`, RFC 8259 section 2: every JSON text in UTF-8 whose value
nests within `DEPTH_MAX` and that `Decodable` holds of is read to `Ok`.
-/
module
public import Json.Proofs.FloatsComplete
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- `finish` takes a text store whose rest is space. -/
theorem finish_complete {p : Parser} (fits : Fits p.src) (hp : p.Text) (hu : Ws (scan.rest p.src p.pos)) :
    ∃ q, Parser.finish p = ok (.Ok (), q) := by
  obtain ⟨w, j, hpk, hs, hw, hstop⟩ := text_peek_spec (p := p) fits
  unfold Parser.finish
  simp only [is_value_text hp, bind_ok, Bool.false_eq_true, ite_false, hpk, uncurry_apply_pair]
  cases hr : scan.rest p.src j with
  | nil => exact ⟨_, rfl⟩
  | cons b r =>
    exfalso
    have h1 := hs.1
    rw [hr] at h1
    apply hstop b (by rw [hr]; simp)
    exact hu b (by rw [h1]; simp)

theorem follow_ws {u : Text} (hu : Ws u) : Follow u := by
  intro b hb
  cases u with
  | nil => cases hb
  | cons c u => simp at hb; subst hb; exact .inl (hu _ List.mem_cons_self)

/-- `Value::decode` reads every value the text holds that nests within the parser's room. -/
theorem value_decode_complete {p : Parser} (hr : Ready p) {w v R : Text} {j : JVal}
    (h : scan.rest p.src p.pos = w ++ (v ++ R)) (hw : Ws w) (hv : Den v j) (hR : Follow R)
    (hW : Within (p.remaining_depth.val - 1) j) (hd : Decodable j) (hrd : p.remaining_depth.val ≤ 128)
    (hroom : ∀ sc P, p.store = .Text sc P →
      P.values.val.length + P.entries.val.length + p.src.val.length + 1 ≤ Usize.max) :
    ∃ x q, value.Value.Insts.JsonDeDecode.decode p = ok (.Ok x, q) ∧ Span p.src p.pos (w ++ v) q.pos ∧
      q.src = p.src ∧ q.Text := by
  obtain ⟨x, q, fl, hdf, hsp, hsrc, htx⟩ := decode_floats_complete (fl0 := Array.to_slice (Std.Array.empty (Std.Usize × F64)))
    hr (by simp [Array.to_slice, Std.Array.empty]) h hw hv hR hW hd hrd hroom
  refine ⟨x, q, ?_, hsp, hsrc, htx⟩
  unfold value.Value.Insts.JsonDeDecode.decode value.decode.decode_value
  simp only [lift, bind_ok]
  rw [hdf, bind_ok]
  rfl

/-- RFC 8259 §2: `from_slice::<Value>` takes every JSON text in UTF-8 whose value nests within
`DEPTH_MAX` and that `Decodable` holds of. -/
theorem value_from_slice_complete {bytes : Slice Std.U8} (fits : Fits bytes) (hv : utf8.Valid bytes.val)
    {j : JVal} (hD : Document bytes.val j) (hW : Within 127 j) (hd : Decodable j) :
    ∃ x, from_slice value.Value.Insts.JsonDeDecode bytes = ok (.Ok x) := by
  obtain ⟨w, v, u, hb, hw, hden, hu⟩ := hD
  unfold from_slice core.str.converts.from_utf8
  split
  swap
  · rename_i hn; exact absurd (ByteArray.validateUTF8_eq_true_iff.mpr hv) hn
  rw [bind_ok]
  simp only
  unfold from_str
  rw [show value.Value.Insts.JsonDeDecode.decode_text_whole = fun _ => ok none from rfl, bind_ok]
  simp only
  unfold parse_str
  simp only [read.Parser.new, alloc.string.String.new, value.decode.Pools.new, bind_ok]
  generalize hp0 : ({ src := bytes, pos := 0#usize, remaining_depth := stack.RECURSION_LIMIT, content := false, skip_key := read.SkipKey.None, strict := false, store := read.Store.Text "" { entries := alloc.vec.Vec.new (String × value.Value), values := alloc.vec.Vec.new value.Value }, ignored := none } : Parser) = p0
  have hr0 : Ready p0 := by subst hp0; exact ⟨fits, hv, by simp, ⟨_, _, rfl⟩, rfl, rfl, rfl⟩
  have hrest0 : scan.rest p0.src p0.pos = w ++ (v ++ u) := by
    subst hp0; simp [scan.rest, hb]
  obtain ⟨x, q, hdec, hsp, hsrc, htx⟩ := value_decode_complete hr0 hrest0 hw hden (follow_ws hu)
    (by subst hp0; simpa [fb_rl] using hW) hd (by subst hp0; simp [fb_rl])
    (fun sc P hst => by
      subst hp0
      simp only [read.Store.Text.injEq] at hst
      obtain ⟨-, rfl⟩ := hst
      have := fits; unfold Fits at this
      simp [alloc.vec.Vec.new]; omega)
  have hqr : scan.rest q.src q.pos = u := by
    rw [hsrc]; exact rest_of_span hsp (by rw [hrest0]; simp)
  obtain ⟨q', hfin⟩ := finish_complete (by rw [hsrc, ← hp0]; exact fits) htx (by rw [hqr]; exact hu)
  refine ⟨x, ?_⟩
  unfold decode_whole
  simp only [hdec, bind_ok, uncurry_apply_pair, branch_ok, hfin, read.Parser.release]

end json.read

namespace json.read
open rfc8259 scan


/-- An `Ok` from `from_slice` means the bytes are UTF-8. -/
theorem from_slice_valid {T : Type} (DI : de.Decode T) {bytes : Slice Std.U8} {x : T}
    (h : from_slice DI bytes = ok (.Ok x)) : utf8.Valid bytes.val := by
  unfold from_slice core.str.converts.from_utf8 at h
  split at h
  · rename_i hval; exact ByteArray.validateUTF8_eq_true_iff.mp hval
  · rw [bind_ok] at h
    simp only at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp at h

end json.read

namespace json
open rfc8259

/-- **`from_slice::<Value>`, both ways.** RFC 8259 §2, §4, §6, §8.1 and §9: `from_slice::<Value>`
answers `Ok` exactly on UTF-8 bytes that are a JSON text whose value nests within `DEPTH_MAX`,
repeats no name in an object, and holds only numbers the decoder takes; and its answer is that
value. -/
theorem value_from_slice_iff {bytes : Slice Std.U8} (fits : scan.Fits bytes) :
    (∃ x, from_slice value.Value.Insts.JsonDeDecode bytes = ok (.Ok x)) ↔
      utf8.Valid bytes.val ∧ ∃ j, read.Document bytes.val j ∧ Within 127 j ∧ Decodable j := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨j, hd, hw, hdc, -⟩ := value_from_slice_accepts fits h
    exact ⟨read.from_slice_valid _ h, j, hd, hw, hdc⟩
  · rintro ⟨hv, j, hd, hw, hdc⟩
    exact read.value_from_slice_complete fits hv hd hw hdc

/-- Completeness with the answer: the value `from_slice::<Value>` answers is the text's value. -/
theorem value_from_slice_denotes {bytes : Slice Std.U8} (fits : scan.Fits bytes)
    (hv : utf8.Valid bytes.val) {j : JVal} (hd : read.Document bytes.val j) (hw : Within 127 j)
    (hdc : Decodable j) :
    ∃ x, from_slice value.Value.Insts.JsonDeDecode bytes = ok (.Ok x) ∧ Denotes j x := by
  obtain ⟨x, h⟩ := read.value_from_slice_complete fits hv hd hw hdc
  exact ⟨x, h, ((read.value_from_slice_sound fits h).2 j hd).1⟩

end json
