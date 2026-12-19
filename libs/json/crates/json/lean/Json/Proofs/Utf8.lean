/-
What the parser's string reads need of UTF-8: a source that `from_utf8` accepted has a character
boundary after every ASCII octet and at every ASCII octet, so the text between two of them is
UTF-8 too, and `str::to_owned` gives back exactly its octets.
-/
module
public import Aeneas
public import Json.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std

namespace json.utf8

/-- The octets `l` are UTF-8. -/
def Valid (l : List Std.U8) : Prop := (bytesOf l).IsValidUTF8

theorem bytesOf_data (l : List Std.U8) :
    (bytesOf l).data = (l.map fun b => UInt8.ofBitVec b.bv).toArray := rfl

theorem bytesOf_size (l : List Std.U8) : (bytesOf l).size = l.length := by
  simp [ByteArray.size, bytesOf_data]

theorem bytesOf_getElem (l : List Std.U8) (i : Nat) (h : i < (bytesOf l).size) :
    (bytesOf l)[i] = UInt8.ofBitVec (l[i]'(by rwa [bytesOf_size] at h)).bv := by
  simp [ByteArray.getElem_eq_getElem_data, bytesOf_data]

theorem bytesOf_extract (l : List Std.U8) (a b : Nat) :
    (bytesOf l).extract a b = bytesOf (l.extract a b) := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract, bytesOf_data]
  apply Array.toList_inj.mp
  simp [List.extract, List.map_take, List.map_drop]

/-- A `String` built from UTF-8 octets gives them back. -/
theorem utf8_fromUTF8 {l : List Std.U8} (h : Valid l) : utf8 (String.fromUTF8 (bytesOf l) h) = l := by
  simp only [utf8, String.fromUTF8, bytesOf_data, List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp, id]

theorem stringOf_valid {t : Str} (h : Valid t.val) : ∃ s, stringOf t = some s ∧ utf8 s = t.val :=
  ⟨String.fromUTF8 (bytesOf t.val) h,
    by simp only [stringOf, String.fromUTF8?, dif_pos (show (bytesOf t.val).IsValidUTF8 from h)],
    utf8_fromUTF8 h⟩

theorem ascii_first {b : UInt8} (h : b.toNat < 0x80) : b.IsUTF8FirstByte := by
  have all : ∀ n : Fin 0x80, (UInt8.ofNat n.val).IsUTF8FirstByte := by decide +kernel
  simpa using all ⟨_, h⟩

theorem first_boundary {b : UInt8} (h : b.IsUTF8FirstByte) : b.toNat < 0x80 ∨ 0xC0 ≤ b.toNat := by
  have all : ∀ n : Fin 256, (UInt8.ofNat n.val).IsUTF8FirstByte → n.val < 0x80 ∨ 0xC0 ≤ n.val := by
    decide +kernel
  exact all ⟨_, b.toNat_lt⟩ (by simpa using h)

theorem ofBitVec_toNat (b : Std.U8) : (UInt8.ofBitVec b.bv).toNat = b.val := by
  rw [UInt8.toNat_ofBitVec]; rfl

section
variable {l : List Std.U8} (hv : Valid l)

/-- The string of the source's octets. -/
abbrev str : String := String.ofByteArray (bytesOf l) hv

theorem str_size : (str hv).utf8ByteSize = l.length := by
  simp [String.utf8ByteSize, ← String.size_toByteArray, bytesOf_size]

/-- An ASCII octet starts a character. -/
theorem valid_ascii {i : Nat} (hi : i < l.length) (ha : (l[i]'hi).val < 0x80) :
    (⟨i⟩ : String.Pos.Raw).IsValid (str hv) := by
  rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte]
  refine .inr ⟨by simp [String.Pos.Raw.lt_iff, str_size, hi], ?_⟩
  rw [String.getUTF8Byte_eq_getElem]
  simp only [str]
  rw [bytesOf_getElem]
  exact ascii_first (by rw [ofBitVec_toNat]; exact ha)

/-- The octet after an ASCII octet starts a character, or ends the text. -/
theorem valid_after_ascii {i : Nat} (hi : i < l.length) (ha : (l[i]'hi).val < 0x80) :
    (⟨i + 1⟩ : String.Pos.Raw).IsValid (str hv) := by
  have h0 := (String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mp (valid_ascii hv hi ha)).2
  refine String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mpr ⟨?_, ?_⟩
  · simp [String.Pos.Raw.le_iff, str_size]; omega
  · simp only [str] at h0 ⊢
    rw [ByteArray.extract_eq_extract_append_extract i (by first | omega | (rw [bytesOf_size]; omega)) (by first | omega | (rw [bytesOf_size]; omega))]
    refine h0.append ?_
    rw [ByteArray.extract_add_one (by first | omega | (rw [bytesOf_size]; omega))]
    have hx : ((bytesOf l)[i]'(by rw [bytesOf_size]; omega)).toNat < 128 := by
      rw [bytesOf_getElem, ofBitVec_toNat]; exact ha
    have all : ∀ n : Fin 128, ByteArray.IsValidUTF8 [UInt8.ofNat n.val].toByteArray := by
      decide +kernel
    simpa using all ⟨_, hx⟩

/-- The octets between two character starts are UTF-8. -/
theorem valid_between {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length)
    (ha : (⟨a⟩ : String.Pos.Raw).IsValid (str hv)) (hb' : (⟨b⟩ : String.Pos.Raw).IsValid (str hv)) :
    Valid (l.extract a b) := by
  unfold Valid
  rw [← bytesOf_extract]
  exact (String.Pos.Raw.isValidUTF8_extract_iff (s := str hv) ⟨a⟩ ⟨b⟩
    (by simp [String.Pos.Raw.le_iff, hab]) (by simp [String.Pos.Raw.le_iff, str_size, hb])).mpr
    (.inr ⟨ha, hb'⟩)

/-- A character start is a boundary as `str::is_char_boundary` reads it. -/
theorem boundary_of_valid {a : Nat} (ha : (⟨a⟩ : String.Pos.Raw).IsValid (str hv)) :
    charBoundary l a = true := by
  rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte] at ha
  unfold charBoundary
  rcases ha with h | ⟨h, hf⟩
  · have : a = l.length := by
      have := congrArg String.Pos.Raw.byteIdx h
      simpa [str_size] using this
    simp [this]
  · have hl : a < l.length := by simpa [String.Pos.Raw.lt_iff, str_size] using h
    rw [String.getUTF8Byte_eq_getElem] at hf
    simp only [str] at hf
    rw [bytesOf_getElem] at hf
    have := first_boundary hf
    rw [ofBitVec_toNat] at this
    simp [List.getElem?_eq_getElem hl, this]

end

end json.utf8
