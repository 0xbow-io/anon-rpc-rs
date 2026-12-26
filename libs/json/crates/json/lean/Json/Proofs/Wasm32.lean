/-
`Json.Wasm32.Funs` extracts `Writer::escape` for wasm32, which pushes a short escape as one
`str` from `short_escape` where the host pushes a backslash and the escape character. On every
escape character the writer passes it, the two write the same text.
-/
module
public import Json.Wasm32.Funs
public import Json.Proofs.Strings
public import Json.Proofs.Text
@[expose] public section
open Aeneas Aeneas.Std Result

namespace json.wasm32

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem escape_short (w : json.ser.Writer) (byte e : Std.U8) (str : String) (hs) (c : Char)
    (he : e ≠ 117#u8) (hse : ser.short_escape e = ok (toStr str hs))
    (hstrof : json.stringOf (toStr str hs) = some str)
    (hstr : str = String.singleton '\\' ++ String.singleton c) (hc : Char.ofNat e.val = c) :
    ser.Writer.escape w byte e = json.ser.Writer.escape w byte e := by
  have hbs : json.ser.BS = 92#u8 := by unfold json.ser.BS; rfl
  unfold ser.Writer.escape json.ser.Writer.escape
  simp only [he, ↓reduceIte, hse, bind_ok, alloc.string.String.push_str, hstrof, alloc.string.String.push,
    Char.Insts.CoreConvertFromU8.from, hbs, hc]
  rw [hstr]
  simp only [String.push_eq_append, String.append_assoc]
  rfl

/-- On each byte `ser::ESCAPE` holds other than 0 (`"`, `\`, `n`, `t`, `r`, `b`, `f` and `u`),
wasm32's `Writer::escape` writes what the host's writes. -/
theorem ser.Writer.escape_eq (w : json.ser.Writer) (byte escape : Std.U8)
    (h : escape ∈ [34#u8, 92#u8, 110#u8, 116#u8, 114#u8, 98#u8, 102#u8, 117#u8]) :
    ser.Writer.escape w byte escape = json.ser.Writer.escape w byte escape := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact escape_short _ _ _ _ _ '"' (by decide) rfl (by decide +kernel) rfl rfl
  · exact escape_short _ _ _ _ _ '\\' (by decide) rfl (by decide +kernel) rfl rfl
  · exact escape_short _ _ _ _ _ 'n' (by decide) rfl (by decide +kernel) rfl rfl
  · exact escape_short _ _ _ _ _ 't' (by decide) rfl (by decide +kernel) rfl rfl
  · exact escape_short _ _ _ _ _ 'r' (by decide) rfl (by decide +kernel) rfl rfl
  · exact escape_short _ _ _ _ _ 'b' (by decide) rfl (by decide +kernel) rfl rfl
  · exact escape_short _ _ _ _ _ 'f' (by decide) rfl (by decide +kernel) rfl rfl
  · unfold ser.Writer.escape json.ser.Writer.escape
    rfl

/-- The escape the host writer passes for an octet it stops at is one of those. -/
theorem escape_of_mem {b e : Std.U8} (hs : scan.Stops b = true) (he : json.ser.escape_of b = ok e) :
    e ∈ [34#u8, 92#u8, 110#u8, 116#u8, 114#u8, 98#u8, 102#u8, 117#u8] := by
  obtain ⟨e', he', -, hcase⟩ := scan.escape_of_spec b
  rw [he, Result.ok.injEq] at he'
  subst he'
  have hb := scan.stops_iff.mp hs
  have hv : e.val = 34 ∨ e.val = 92 ∨ e.val = 110 ∨ e.val = 116 ∨ e.val = 114 ∨ e.val = 98 ∨
      e.val = 102 ∨ e.val = 117 := by
    rcases hcase hs with h | ⟨rfl, -⟩
    · unfold rfc8259.simpleEscape at h
      repeat' split at h
      all_goals first
        | (simp only [Option.some.injEq] at h; omega)
        | cases h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have eq : ∀ n : Nat, e.val = n → n < 256 → e = ⟨BitVec.ofNat 8 n⟩ := fun n h hn =>
    UScalar.eq_of_val_eq (by rw [h]; show n = (BitVec.ofNat 8 n).toNat; simp [Nat.mod_eq_of_lt hn])
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hv with h | h | h | h | h | h | h | h
  all_goals rw [eq _ h (by decide)]; decide

/-- So on every octet the writer escapes, wasm32's `Writer::escape` writes what the host's does. -/
theorem ser.Writer.escape_eq_of_escape (w : json.ser.Writer) {b e : Std.U8} (hs : scan.Stops b = true)
    (he : json.ser.escape_of b = ok e) :
    ser.Writer.escape w b e = json.ser.Writer.escape w b e :=
  ser.Writer.escape_eq w b e (escape_of_mem hs he)

end json.wasm32
