/-
Examples on the dir-2026-12-19 fixtures (`crates/anon-rpc-tor/fixtures`): the first relay of the
microdesc consensus, `r Quintex152 AAjZZA/klH9z41X2fiDC0pC7xyw …`, reaches `Ok` in the checks the
parser theorems are stated over.
-/
import AnonRpcTor.Proofs.DirParse
import AnonRpcTor.Proofs.DirMicrodesc

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Dir

/-- The fixture relay's nickname. -/
def quintexNick : Str := Slice.from [81#u8, 117#u8, 105#u8, 110#u8, 116#u8, 101#u8, 120#u8, 49#u8, 53#u8, 50#u8] (by simp; scalar_tac)

/-- The fixture relay's identity argument. -/
def quintexIdText : Str := Slice.from [65#u8, 65#u8, 106#u8, 90#u8, 90#u8, 65#u8, 47#u8, 107#u8, 108#u8, 72#u8, 57#u8, 122#u8, 52#u8, 49#u8, 88#u8, 50#u8, 102#u8, 105#u8, 68#u8, 67#u8, 48#u8, 112#u8, 67#u8, 55#u8, 120#u8, 121#u8, 119#u8] (by simp; scalar_tac)

/-- The 20 bytes it encodes. -/
def quintexId : List Std.U8 := [0#u8, 8#u8, 217#u8, 100#u8, 15#u8, 228#u8, 148#u8, 127#u8, 115#u8, 227#u8, 85#u8, 246#u8, 126#u8, 32#u8, 194#u8, 210#u8, 144#u8, 187#u8, 199#u8, 44#u8]

/-- `valid_nickname` accepts the fixture nickname (`valid_nickname_spec`). -/
example : dir.consensus.valid_nickname quintexNick = ok true := by
  obtain ⟨b, hb, hiff⟩ := spec_ok_exists (valid_nickname_spec quintexNick)
  rw [hb, hiff.mpr (by
    rw [quintexNick, Slice.from_val]; unfold ValidNickname; decide)]

/-- The fixture identity is the base64 (unpadded) encoding of its 20 bytes. -/
theorem quintex_id_encodes : _root_.ct_base64.EncodesEither quintexId quintexIdText.val := by
  rw [quintexIdText, Slice.from_val]
  right; unfold _root_.ct_base64.Encodes; decide

/-- `array_of` takes a slice of exactly `N` items. -/
theorem array_of_len (N : Std.Usize) (bytes : Slice Std.U8) (h : bytes.val.length = N.val) :
    ∃ a, dir.args.array_of N bytes = ok (some a) := by
  unfold dir.args.array_of core.slice.Slice.split_first_chunk
  have h1 : N.val ≤ bytes.length := by simp [Slice.length, h]
  simp only [h1, _root_.dite_true, bind_ok, core.slice.Slice.is_empty]
  simp [Slice.length, Slice.from_val, h]

/-- The microdescriptor digest of the fixture relay `seele` (its `m` line). -/
def seeleMdText : Str := Slice.from [97#u8, 47#u8, 102#u8, 89#u8, 113#u8, 52#u8, 101#u8, 102#u8, 116#u8, 121#u8, 76#u8, 114#u8, 121#u8, 119#u8, 53#u8, 75#u8, 119#u8, 119#u8, 49#u8, 52#u8, 108#u8, 118#u8, 120#u8, 109#u8, 50#u8, 84#u8, 87#u8, 110#u8, 100#u8, 43#u8, 75#u8, 49#u8, 71#u8, 105#u8, 103#u8, 89#u8, 88#u8, 117#u8, 120#u8, 52#u8, 66#u8, 120#u8, 77#u8] (by simp; scalar_tac)

def seeleMd : List Std.U8 := [107#u8, 247#u8, 216#u8, 171#u8, 135#u8, 159#u8, 183#u8, 34#u8, 235#u8, 203#u8, 14#u8, 74#u8, 195#u8, 13#u8, 120#u8, 150#u8, 252#u8, 102#u8, 217#u8, 53#u8, 167#u8, 119#u8, 226#u8, 181#u8, 26#u8, 40#u8, 24#u8, 94#u8, 236#u8, 120#u8, 7#u8, 19#u8]

theorem seeleMd_encodes : _root_.ct_base64.EncodesEither seeleMd seeleMdText.val := by
  rw [seeleMdText, Slice.from_val]
  right; unfold _root_.ct_base64.Encodes; decide

/-- The `ntor-onion-key` of the first fixture microdescriptor. -/
def mdNtorText : Str := Slice.from [57#u8, 90#u8, 75#u8, 88#u8, 120#u8, 85#u8, 72#u8, 84#u8, 80#u8, 72#u8, 98#u8, 50#u8, 101#u8, 104#u8, 43#u8, 98#u8, 108#u8, 89#u8, 97#u8, 71#u8, 87#u8, 117#u8, 78#u8, 109#u8, 122#u8, 109#u8, 57#u8, 122#u8, 77#u8, 107#u8, 78#u8, 100#u8, 104#u8, 118#u8, 78#u8, 98#u8, 68#u8, 52#u8, 98#u8, 115#u8, 69#u8, 83#u8, 73#u8] (by simp; scalar_tac)

def mdNtor : List Std.U8 := [245#u8, 146#u8, 151#u8, 197#u8, 65#u8, 211#u8, 60#u8, 118#u8, 246#u8, 122#u8, 31#u8, 155#u8, 149#u8, 134#u8, 134#u8, 90#u8, 227#u8, 102#u8, 206#u8, 111#u8, 115#u8, 50#u8, 67#u8, 93#u8, 134#u8, 243#u8, 91#u8, 15#u8, 134#u8, 236#u8, 17#u8, 34#u8]

theorem mdNtor_encodes : _root_.ct_base64.EncodesEither mdNtor mdNtorText.val := by
  rw [mdNtorText, Slice.from_val]
  right; unfold _root_.ct_base64.Encodes; decide

/-- The `id ed25519` of the first fixture microdescriptor. -/
def mdEdText : Str := Slice.from [71#u8, 109#u8, 87#u8, 56#u8, 69#u8, 107#u8, 43#u8, 84#u8, 57#u8, 105#u8, 82#u8, 82#u8, 110#u8, 82#u8, 54#u8, 68#u8, 112#u8, 121#u8, 89#u8, 119#u8, 71#u8, 69#u8, 89#u8, 117#u8, 108#u8, 104#u8, 111#u8, 98#u8, 85#u8, 103#u8, 99#u8, 49#u8, 118#u8, 119#u8, 67#u8, 80#u8, 111#u8, 66#u8, 111#u8, 108#u8, 86#u8, 109#u8, 73#u8] (by simp; scalar_tac)

def mdEd : List Std.U8 := [26#u8, 101#u8, 188#u8, 18#u8, 79#u8, 147#u8, 246#u8, 36#u8, 81#u8, 157#u8, 30#u8, 131#u8, 167#u8, 38#u8, 48#u8, 24#u8, 70#u8, 46#u8, 150#u8, 26#u8, 27#u8, 82#u8, 7#u8, 53#u8, 191#u8, 0#u8, 143#u8, 160#u8, 26#u8, 37#u8, 86#u8, 98#u8]

theorem mdEd_encodes : _root_.ct_base64.EncodesEither mdEd mdEdText.val := by
  rw [mdEdText, Slice.from_val]
  right; unfold _root_.ct_base64.Encodes; decide

/-- `b64_fixed N` reaches `Ok (Some _)` on a text that encodes some bytes, fits `N`'s length
bound, and whose length only `N` bytes encode. -/
theorem b64_fixed_ok (N : Std.Usize) (t : Str) (w : List Std.U8)
    (henc : _root_.ct_base64.EncodesEither w t.val)
    (hfit : t.val.length ≤ 4 * ((N.val + 2) / 3)) (hmax : 4 * ((N.val + 2) / 3) ≤ Usize.max)
    (huniq : ∀ n, (_root_.ct_base64.textLength .Standard n = t.val.length ∨
      _root_.ct_base64.textLength .StandardUnpadded n = t.val.length) → n = N.val) :
    ∃ a, dir.args.b64_fixed N t = ok (some a) := by
  unfold dir.args.b64_fixed
  simp only [core.str.Str.len, bind_ok]
  obtain ⟨i1, hi1, hv1⟩ := spec_ok_exists (UScalar.div_ceil.spec (x := N)
    (y := dir.args.B64_GROUP_BYTES) (by simp [dir.args.B64_GROUP_BYTES]))
  simp only [core.num.Usize.div_ceil]
  rw [hi1, bind_ok]
  have h7 : i1.val = (N.val + 2) / 3 := by
    rw [hv1]; simp [dir.args.B64_GROUP_BYTES, Nat.ceilDiv_eq_add_pred_div]
  obtain ⟨i2, hi2, hv2⟩ := spec_ok_exists (Usize.mul_spec (x := i1) (y := dir.args.B64_GROUP_CHARS)
    (by simp [dir.args.B64_GROUP_CHARS, h7]; omega))
  rw [hi2, bind_ok]
  have hl : ¬ (Slice.len t > i2) := by
    have : i2.val = 4 * ((N.val + 2) / 3) := by
      rw [hv2, h7]; simp [dir.args.B64_GROUP_CHARS]; ring
    simp only [gt_iff_lt, not_lt]
    show (Slice.len t).val ≤ i2.val
    simp only [this]; exact hfit
  simp only [hl, ite_false]
  rw [as_bytes_bind]
  obtain ⟨r, hr, hd⟩ := spec_ok_exists (_root_.ct_base64.decode_padding_optional_spec t)
  rw [hr, bind_ok]
  cases r with
  | Err e => exact (hd.2 w henc).elim
  | Ok v =>
    simp only
    apply array_of_len
    rw [deref_val]
    rcases hd with h | h <;> obtain ⟨h1, -⟩ := h
    · exact huniq _ (Or.inl h1.symm)
    · exact huniq _ (Or.inr h1.symm)

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]

theorem b64_fixed_20 (t : Str) (w : List Std.U8) (henc : _root_.ct_base64.EncodesEither w t.val)
    (ht : t.val.length = 27) : ∃ a, dir.args.b64_fixed 20#usize t = ok (some a) :=
  b64_fixed_ok _ t w henc (by simp [ht]) (by have := usize_max_ge; simp; omega) (by
    intro n hn
    simp only [ht, _root_.ct_base64.textLength, _root_.ct_base64.symbolCount,
      _root_.ct_base64.Alphabet.pad] at hn
    simp at hn ⊢; omega)

theorem b64_fixed_32 (t : Str) (w : List Std.U8) (henc : _root_.ct_base64.EncodesEither w t.val)
    (ht : t.val.length = 43) : ∃ a, dir.args.b64_fixed 32#usize t = ok (some a) :=
  b64_fixed_ok _ t w henc (by simp [ht]) (by have := usize_max_ge; simp; omega) (by
    intro n hn
    simp only [ht, _root_.ct_base64.textLength, _root_.ct_base64.symbolCount,
      _root_.ct_base64.Alphabet.pad] at hn
    simp at hn ⊢; omega)

/-- `b64_fixed` decodes the fixture identity, the `r` argument `router_status_r` reads. -/
example : ∃ a, dir.args.b64_fixed 20#usize quintexIdText = ok (some a) :=
  b64_fixed_20 _ _ quintex_id_encodes (by simp [quintexIdText, Slice.from_val])

/-- `b64_fixed` decodes the fixture microdescriptor digest, the `m` argument `router_status_m`
reads. -/
example : ∃ a, dir.args.b64_fixed 32#usize seeleMdText = ok (some a) :=
  b64_fixed_32 _ _ seeleMd_encodes (by simp [seeleMdText, Slice.from_val])

/-- `b64_fixed` decodes the fixture `ntor-onion-key` and `id ed25519`, the values
`parse_document_keys` reads. -/
example : ∃ a, dir.args.b64_fixed 32#usize mdNtorText = ok (some a) :=
  b64_fixed_32 _ _ mdNtor_encodes (by simp [mdNtorText, Slice.from_val])

example : ∃ a, dir.args.b64_fixed 32#usize mdEdText = ok (some a) :=
  b64_fixed_32 _ _ mdEd_encodes (by simp [mdEdText, Slice.from_val])

set_option maxRecDepth 8000 in
/-- The first fixture microdescriptor (`microdescs.zst`), whose SHA-256 is the consensus's
`m /t1wsFjGbN15Apy/oQ7S+N0DsHOBF2nxO8VPXvgznw0`. -/
def firstMd : Str := Slice.from [111#u8, 110#u8, 105#u8, 111#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 10#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 66#u8, 69#u8, 71#u8, 73#u8, 78#u8, 32#u8, 82#u8, 83#u8, 65#u8, 32#u8, 80#u8, 85#u8, 66#u8, 76#u8, 73#u8, 67#u8, 32#u8, 75#u8, 69#u8, 89#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 10#u8, 77#u8, 73#u8, 71#u8, 74#u8, 65#u8, 111#u8, 71#u8, 66#u8, 65#u8, 75#u8, 81#u8, 90#u8, 49#u8, 107#u8, 109#u8, 111#u8, 56#u8, 88#u8, 50#u8, 72#u8, 57#u8, 100#u8, 74#u8, 101#u8, 65#u8, 105#u8, 71#u8, 109#u8, 109#u8, 50#u8, 79#u8, 105#u8, 48#u8, 88#u8, 77#u8, 86#u8, 89#u8, 75#u8, 88#u8, 114#u8, 70#u8, 77#u8, 110#u8, 71#u8, 57#u8, 103#u8, 51#u8, 89#u8, 110#u8, 111#u8, 84#u8, 87#u8, 79#u8, 49#u8, 110#u8, 114#u8, 48#u8, 51#u8, 108#u8, 74#u8, 80#u8, 118#u8, 110#u8, 77#u8, 10#u8, 74#u8, 88#u8, 106#u8, 52#u8, 104#u8, 120#u8, 120#u8, 57#u8, 88#u8, 66#u8, 72#u8, 75#u8, 107#u8, 119#u8, 114#u8, 52#u8, 98#u8, 71#u8, 50#u8, 75#u8, 101#u8, 84#u8, 56#u8, 117#u8, 109#u8, 120#u8, 84#u8, 86#u8, 100#u8, 50#u8, 114#u8, 47#u8, 76#u8, 79#u8, 85#u8, 120#u8, 107#u8, 103#u8, 117#u8, 47#u8, 48#u8, 110#u8, 105#u8, 122#u8, 97#u8, 67#u8, 115#u8, 52#u8, 116#u8, 66#u8, 113#u8, 115#u8, 97#u8, 117#u8, 72#u8, 54#u8, 104#u8, 76#u8, 56#u8, 49#u8, 116#u8, 88#u8, 83#u8, 105#u8, 10#u8, 48#u8, 118#u8, 120#u8, 89#u8, 104#u8, 82#u8, 55#u8, 86#u8, 118#u8, 116#u8, 116#u8, 52#u8, 75#u8, 51#u8, 105#u8, 100#u8, 118#u8, 108#u8, 77#u8, 118#u8, 122#u8, 68#u8, 105#u8, 116#u8, 43#u8, 108#u8, 56#u8, 76#u8, 115#u8, 101#u8, 84#u8, 52#u8, 102#u8, 111#u8, 113#u8, 122#u8, 50#u8, 68#u8, 68#u8, 65#u8, 65#u8, 79#u8, 79#u8, 50#u8, 110#u8, 111#u8, 121#u8, 54#u8, 76#u8, 106#u8, 67#u8, 118#u8, 65#u8, 103#u8, 77#u8, 66#u8, 65#u8, 65#u8, 69#u8, 61#u8, 10#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 69#u8, 78#u8, 68#u8, 32#u8, 82#u8, 83#u8, 65#u8, 32#u8, 80#u8, 85#u8, 66#u8, 76#u8, 73#u8, 67#u8, 32#u8, 75#u8, 69#u8, 89#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 10#u8, 110#u8, 116#u8, 111#u8, 114#u8, 45#u8, 111#u8, 110#u8, 105#u8, 111#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 32#u8, 57#u8, 90#u8, 75#u8, 88#u8, 120#u8, 85#u8, 72#u8, 84#u8, 80#u8, 72#u8, 98#u8, 50#u8, 101#u8, 104#u8, 43#u8, 98#u8, 108#u8, 89#u8, 97#u8, 71#u8, 87#u8, 117#u8, 78#u8, 109#u8, 122#u8, 109#u8, 57#u8, 122#u8, 77#u8, 107#u8, 78#u8, 100#u8, 104#u8, 118#u8, 78#u8, 98#u8, 68#u8, 52#u8, 98#u8, 115#u8, 69#u8, 83#u8, 73#u8, 10#u8, 102#u8, 97#u8, 109#u8, 105#u8, 108#u8, 121#u8, 45#u8, 105#u8, 100#u8, 115#u8, 32#u8, 101#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8, 58#u8, 70#u8, 99#u8, 105#u8, 97#u8, 43#u8, 105#u8, 54#u8, 55#u8, 43#u8, 43#u8, 48#u8, 52#u8, 107#u8, 74#u8, 67#u8, 48#u8, 101#u8, 56#u8, 112#u8, 43#u8, 98#u8, 112#u8, 116#u8, 67#u8, 71#u8, 83#u8, 108#u8, 109#u8, 51#u8, 82#u8, 73#u8, 66#u8, 57#u8, 54#u8, 109#u8, 117#u8, 83#u8, 119#u8, 113#u8, 107#u8, 85#u8, 72#u8, 107#u8, 10#u8, 105#u8, 100#u8, 32#u8, 101#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8, 32#u8, 71#u8, 109#u8, 87#u8, 56#u8, 69#u8, 107#u8, 43#u8, 84#u8, 57#u8, 105#u8, 82#u8, 82#u8, 110#u8, 82#u8, 54#u8, 68#u8, 112#u8, 121#u8, 89#u8, 119#u8, 71#u8, 69#u8, 89#u8, 117#u8, 108#u8, 104#u8, 111#u8, 98#u8, 85#u8, 103#u8, 99#u8, 49#u8, 118#u8, 119#u8, 67#u8, 80#u8, 111#u8, 66#u8, 111#u8, 108#u8, 86#u8, 109#u8, 73#u8, 10#u8] (by simp; scalar_tac)

/-- `microdesc_digest` reaches `Ok` on it, with FIPS 180-4's SHA-256 of the text. -/
example : ∃ r, dir.microdesc.microdesc_digest firstMd = ok r ∧
    Sha2Hmac.Model.bytes (r.val.map Sha2Hmac.w8) =
      Sha2.Spec.Bytes.sha256 (Sha2Hmac.Model.bytes (firstMd.val.map Sha2Hmac.w8)) :=
  spec_ok_exists (microdesc_digest_spec firstMd)

end AnonRpcTor.Proofs.Dir
