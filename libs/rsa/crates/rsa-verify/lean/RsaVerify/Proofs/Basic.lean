/-
Octet strings: a Rust byte list as the specification's `ByteArray` (`oct`), the nonnegative
integer it encodes (`osn`, RFC 8017's OS2IP on lists), and the facts the proofs share about
lengths, octets and comparison.
-/
import RsaVerify.Funs
import Rsa
import EccField.Proofs.Public
import Sha2Hmac.Proofs.Hash256
import Sha2Hmac.Proofs.Hash512
import Sha2Hmac.Proofs.Mgf1

open Aeneas Aeneas.Std Result

namespace RsaVerify

open Sha2Hmac (w8)

/-- A Rust byte list as the specification's octet string. -/
def oct (l : List Std.U8) : ByteArray := Sha2Hmac.Model.bytes (l.map w8)

theorem w8_inj {a b : Std.U8} (h : w8 a = w8 b) : a = b := by
  apply UScalar.eq_of_val_eq
  rw [← Sha2Hmac.w8_toNat, ← Sha2Hmac.w8_toNat, h]

theorem w8_eq_iff (a b : Std.U8) : w8 a = w8 b ↔ a = b := ⟨w8_inj, congrArg _⟩

theorem w8_eq_ofNat (a : Std.U8) (n : Nat) (hn : n < 256) : w8 a = UInt8.ofNat n ↔ a.val = n := by
  rw [← UInt8.toNat_inj, Sha2Hmac.w8_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

@[simp] theorem size_oct (l : List Std.U8) : (oct l).size = l.length := by
  simp [oct, Sha2Hmac.Model.bytes, ByteArray.size]

theorem bytes_inj {a b : List UInt8} (h : Sha2Hmac.Model.bytes a = Sha2Hmac.Model.bytes b) :
    a = b := by
  simpa [Sha2Hmac.Model.bytes] using h

theorem oct_inj {a b : List Std.U8} (h : oct a = oct b) : a = b :=
  List.map_injective_iff.mpr (fun _ _ => w8_inj) (bytes_inj h)

theorem oct_eq_iff (a b : List Std.U8) : oct a = oct b ↔ a = b := ⟨oct_inj, congrArg _⟩

theorem bytes_append (a b : List UInt8) :
    Sha2Hmac.Model.bytes a ++ Sha2Hmac.Model.bytes b = Sha2Hmac.Model.bytes (a ++ b) := by
  apply ByteArray.ext
  simp [Sha2Hmac.Model.bytes, ByteArray.data_append]

theorem oct_append (a b : List Std.U8) : oct a ++ oct b = oct (a ++ b) := by
  rw [oct, oct, bytes_append, ← List.map_append, oct]

theorem oct_data (l : List Std.U8) : (oct l).data = (l.map w8).toArray := rfl

theorem oct_get! (l : List Std.U8) (i : Nat) (h : i < l.length) : (oct l).get! i = w8 l[i]! := by
  rw [ByteArray.get!, oct_data]
  simp [h]

theorem bytes_extract (l : List UInt8) (a b : Nat) :
    (Sha2Hmac.Model.bytes l).extract a b = Sha2Hmac.Model.bytes ((l.take b).drop a) := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  simp [Sha2Hmac.Model.bytes, List.drop_take]

theorem oct_extract (l : List Std.U8) (a b : Nat) :
    (oct l).extract a b = oct ((l.take b).drop a) := by
  rw [oct, bytes_extract, oct, List.map_drop, List.map_take]

theorem u8_lt (x : Std.U8) : x.val < 256 := by scalar_tac

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  simp only [Usize.max, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- A computation that meets a specification returns a value that meets it. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ r => p r ⦄) :
    ∃ r, m = ok r ∧ p r := by
  cases m with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- A computation whose result has the value of `x` returns `x`. -/
theorem eq_ok {ty : UScalarTy} {m : Result (UScalar ty)} {x : UScalar ty}
    (h : m ⦃ r => r.val = x.val ⦄) : m = ok x := by
  obtain ⟨v, hv, e⟩ := eq_ok_of_spec h
  rw [hv, UScalar.eq_of_val_eq e]

/-! ## OS2IP -/

/-- The integer a big-endian byte list encodes (RFC 8017 section 4.2). -/
def osn : List Std.U8 → Nat
  | [] => 0
  | a :: t => a.val * 256 ^ t.length + osn t

theorem osn_lt (l : List Std.U8) : osn l < 256 ^ l.length := by
  induction l with
  | nil => simp [osn]
  | cons a t ih =>
    have ha : a.val + 1 ≤ 256 := by scalar_tac
    have := Nat.mul_le_mul_right (256 ^ t.length) ha
    rw [osn, List.length_cons, Nat.pow_succ]
    nlinarith

theorem osn_append (a b : List Std.U8) : osn (a ++ b) = osn a * 256 ^ b.length + osn b := by
  induction a with
  | nil => simp [osn]
  | cons x t ih => simp only [List.cons_append, osn, ih, List.length_append, Nat.pow_add]; ring

theorem osn_singleton (a : Std.U8) : osn [a] = a.val := by simp [osn]

theorem foldl_osn (l : List Std.U8) (x : Nat) :
    (l.map w8).foldl (fun x b => x * 256 + b.toNat) x = x * 256 ^ l.length + osn l := by
  induction l generalizing x with
  | nil => simp [osn]
  | cons a t ih =>
    rw [List.map_cons, List.foldl_cons, ih, osn, List.length_cons, Nat.pow_succ,
      Sha2Hmac.w8_toNat]
    ring

theorem foldlM_loop_bytes {β : Type} (f : β → UInt8 → Id β) (l : List UInt8)
    (h : (Sha2Hmac.Model.bytes l).size ≤ (Sha2Hmac.Model.bytes l).size) (i j : Nat) (x : β)
    (hij : i + j = l.length) :
    ByteArray.foldlM.loop f (Sha2Hmac.Model.bytes l) (Sha2Hmac.Model.bytes l).size h i j x =
      (l.drop j).foldl (fun x b => (f x b).run) x := by
  have hs : (Sha2Hmac.Model.bytes l).size = l.length := by
    simp [Sha2Hmac.Model.bytes, ByteArray.size]
  induction i generalizing j x with
  | zero =>
    unfold ByteArray.foldlM.loop
    rw [List.drop_of_length_le (by omega)]
    split <;> rfl
  | succ i ih =>
    unfold ByteArray.foldlM.loop
    have hj : j < l.length := by omega
    rw [dite_eq_left (by omega), List.drop_eq_getElem_cons hj, List.foldl_cons]
    exact ih (j + 1) _ (by omega)

theorem foldl_bytes {β : Type} (f : β → UInt8 → β) (l : List UInt8) (x : β) :
    (Sha2Hmac.Model.bytes l).foldl f x = l.foldl f x := by
  rw [ByteArray.foldl, ByteArray.foldlM, dite_eq_left (le_refl _)]
  exact foldlM_loop_bytes (fun a b => pure (f a b)) l _ _ 0 x (by
    simp [Sha2Hmac.Model.bytes, ByteArray.size])

/-- The specification's OS2IP is `osn`. -/
theorem os2ip_oct (l : List Std.U8) : Rsa.Spec.os2ip (oct l) = osn l := by
  rw [Rsa.Spec.os2ip, oct, foldl_bytes, foldl_osn]
  simp

/-- Octet `i` from the end is base-256 digit `i`. -/
theorem osn_digit (l : List Std.U8) (i : Nat) (h : i < l.length) :
    osn l / 256 ^ i % 256 = (l[l.length - 1 - i]!).val := by
  have hs : l = l.take (l.length - 1 - i) ++ (l[l.length - 1 - i]! :: l.drop (l.length - i)) := by
    have h1 : l.length - 1 - i < l.length := by omega
    have h2 : l.length - i = l.length - 1 - i + 1 := by omega
    rw [getElem!_pos l _ h1, h2, ← List.drop_eq_getElem_cons h1, List.take_append_drop]
  have hd : (l.drop (l.length - i)).length = i := by rw [List.length_drop]; omega
  have hlt := u8_lt l[l.length - 1 - i]!
  conv_lhs => rw [hs]
  rw [osn_append, osn, List.length_cons, hd]
  have hr := osn_lt (l.drop (l.length - i))
  rw [hd] at hr
  rw [show osn (l.take (l.length - 1 - i)) * 256 ^ (i + 1) +
      ((l[l.length - 1 - i]!).val * 256 ^ i + osn (l.drop (l.length - i))) =
      osn (l.drop (l.length - i)) + 256 ^ i *
        (osn (l.take (l.length - 1 - i)) * 256 + (l[l.length - 1 - i]!).val) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.mul_add_mod', Nat.mod_eq_of_lt hlt]

theorem osn_inj {a b : List Std.U8} (hl : a.length = b.length) (h : osn a = osn b) : a = b := by
  apply List.ext_getElem hl
  intro j h1 h2
  have ea := osn_digit a (a.length - 1 - j) (by omega)
  have eb := osn_digit b (b.length - 1 - j) (by omega)
  rw [show a.length - 1 - (a.length - 1 - j) = j by omega, getElem!_pos a _ h1] at ea
  rw [show b.length - 1 - (b.length - 1 - j) = j by omega, getElem!_pos b _ h2] at eb
  apply UScalar.eq_of_val_eq
  rw [← ea, ← eb, h, hl]

/-- The low octet decides parity. -/
theorem osn_mod_two (l : List Std.U8) (h : 0 < l.length) :
    osn l % 2 = (l[l.length - 1]!).val % 2 := by
  have := osn_digit l 0 h
  simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero] at this
  rw [← this]
  omega

/-! ## I2OSP -/

/-- The specification's I2OSP on byte lists: the list of `len` octets that encodes `x` is its
output when `x < 256^len`. -/
theorem i2osp_oct (l : List Std.U8) : Rsa.Spec.i2osp (osn l) l.length = some (oct l) := by
  rw [Rsa.Spec.i2osp, Sha2.Spec.i2osp]
  have h := osn_lt l
  rw [ite_eq_right (by omega)]
  congr 1
  apply ByteArray.ext
  rw [oct_data]
  apply Array.ext
  · simp
  · intro j h1 h2
    have hj : j < l.length := by simpa using h1
    have := osn_digit l (l.length - 1 - j) (by omega)
    rw [show l.length - 1 - (l.length - 1 - j) = j by omega, getElem!_pos l _ hj] at this
    simp only [Array.getElem_ofFn, this, List.getElem_toArray, List.getElem_map]
    rw [eq_comm, w8_eq_ofNat _ _ (by scalar_tac)]

theorem i2osp_none (x len : Nat) (h : 256 ^ len ≤ x) : Rsa.Spec.i2osp x len = none := by
  rw [Rsa.Spec.i2osp, Sha2.Spec.i2osp, ite_eq_left h]

end RsaVerify
