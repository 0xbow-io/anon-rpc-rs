/-
ASCII octets are valid UTF-8, so the digits an encode writes keep `from_utf8_unchecked`'s contract
and make `String::from_utf8` return a string.
-/
import CtHex.Proofs.Spec

open Aeneas Aeneas.Std Result

namespace ct_hex

theorem octets_cons (b : Std.U8) (s : List Std.U8) :
    octets (b :: s) = octets [b] ++ octets s := by
  ext1
  simp [octets]

/-- One octet below 128 encodes the character of that code. -/
theorem ascii_octet (b : Std.U8) (h : b.val < 128) : (octets [b]).IsValidUTF8 := by
  have h8 : ∀ n < 128, (ByteArray.mk #[UInt8.ofBitVec (BitVec.ofNat 8 n)]).validateUTF8 = true := by
    decide +kernel
  have hb := h8 b.val h
  have : b.bv = BitVec.ofNat 8 b.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [← this] at hb
  exact ByteArray.validateUTF8_eq_true_iff.mp hb

/-- Octets below 128 are valid UTF-8. -/
theorem ascii_valid (s : List Std.U8) (h : ∀ b ∈ s, b.val < 128) : (octets s).IsValidUTF8 := by
  induction s with
  | nil => exact ByteArray.isValidUTF8_empty
  | cons b s ih =>
    rw [octets_cons]
    exact (ascii_octet b (h b (by simp))).append (ih fun c hc => h c (by simp [hc]))

theorem encodes_ascii (upper : Bool) (bytes digits : List Std.U8) (he : Encodes upper bytes digits) :
    ∀ b ∈ digits, b.val < 128 := by
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have := (encodes_digits upper bytes digits he j hj).1
  rwa [getElem!_pos digits j hj] at this

/-- `digits_text` returns the digits an encode wrote as text: they are valid UTF-8. -/
theorem digits_text_spec (upper : Bool) (bytes : List Std.U8) (out : Slice Std.U8)
    (he : Encodes upper bytes out.val) : digits_text out ⦃ s => s = out ⦄ := by
  unfold digits_text core.str.converts.from_utf8_unchecked
  rw [ite_eq_left (ByteArray.validateUTF8_eq_true_iff.mpr
    (ascii_valid out.val (encodes_ascii upper bytes out.val he)))]
  exact (WP.spec_ok (α := Str) out (p := fun s => s = out)).mpr rfl

/-- The octets of a string, as a list. -/
def textOctets (s : String) : List Std.U8 := s.toByteArray.data.toList.map fun b => ⟨b.toBitVec⟩

theorem textOctets_ofByteArray (v : List Std.U8) (h : (octets v).IsValidUTF8) :
    textOctets (.ofByteArray (octets v) h) = v := by
  simp [textOctets, octets, Function.comp_def]

end ct_hex
