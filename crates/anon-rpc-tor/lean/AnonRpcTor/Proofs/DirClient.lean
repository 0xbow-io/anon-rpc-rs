/-
`dirclient`'s extracted functions (`src/dirclient.rs`) against `Spec.Http`, the directory
client's HTTP from dir-spec and RFC 9110/9112:
- `token_spec`, `is_token_spec`: `token` and the table `is_token` reads are `tchar`
  (RFC 9110 §5.6.2), for every octet;
- `is_text_spec`: `is_text` is `fieldText` (HTAB, SP, VCHAR, obs-text), for every octet;
- `newline_spec`: `Cursor::newline` reads a line terminator as `lineEnd` (RFC 9112 §2.2) for
  every cursor;
- `skip_empty_lines_spec`: the skipping of empty lines before the status line is `skipEmpty`;
- `request_spec`: `request` writes `Spec.Http.request` for every path, encoding choice and date.
The response head's other functions (`parse_head`, `status_line`, `header`, `text_len`,
`Head::encoding`) are outside the extraction; `Parity` checks them against `Spec.Http.readHead`
and `Spec.Http.encoding` on vectors.
-/
import AnonRpcTor.Proofs.Octets
import AnonRpcTor.Spec.DirClient
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec.Http

/-- Every octet is `ofNat` of its value below 256. -/
theorem u8_cases (b : Std.U8) : ∃ n, ∃ h : n < 256, b = ⟨BitVec.ofNatLT n h⟩ := by
  obtain ⟨bv⟩ := b
  refine ⟨bv.toNat, bv.isLt, ?_⟩
  simp

theorem token_spec (b : Std.U8) : dirclient.token b = ok (tchar b.val) := by
  obtain ⟨n, h, rfl⟩ := u8_cases b
  interval_cases n <;> rfl


theorem is_text_spec (b : Std.U8) : dirclient.is_text b = ok (fieldText b.val) := by
  obtain ⟨n, h, rfl⟩ := u8_cases b
  interval_cases n <;> rfl

/-- The table `TOKEN` builds: entry `i` is `tchar i`. -/
theorem token_table_spec :
    dirclient.TOKEN ⦃ t => ∀ i < 256, t.val[i]! = tchar i ⦄ := by
  unfold dirclient.TOKEN dirclient.TOKEN_loop
  apply loop.spec_decr_nat (fun (p : Array Bool 256#usize × Std.U8) => 256 - p.2.val)
    (fun p => ∀ i < p.2.val, p.1.val[i]! = tchar i)
  · rintro ⟨t, byte⟩ hinv
    simp only at hinv ⊢
    unfold dirclient.TOKEN_loop.body
    rw [token_spec]
    simp only [bind_ok, lift]
    have hb : byte.val < 256 := byte.hBounds
    have hcast : (UScalar.cast UScalarTy.Usize byte).val = byte.val := by scalar_tac
    have hmax : (core.num.U8.MAX).val = 255 := by simp [core.num.U8.MAX, U8.rMax]
    have hset : ∀ i < byte.val + 1,
        (Std.Array.set t (UScalar.cast UScalarTy.Usize byte) (tchar byte.val)).val[i]! = tchar i := by
      intro i hi
      rw [Std.Array.set_val_eq, hcast]
      have hlen : t.val.length = 256 := by simp
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set]
      by_cases hib : byte.val = i
      · subst hib; simp [hlen, hb]
      · simp only [hib, ite_false, ← List.getElem!_eq_getElem?_getD]; exact hinv i (by omega)
    step*
    · have hbm : byte.val = 255 := by rw [← hmax]; simp_all
      subst index_mut_back_post
      rename_i heq
      rw [← heq]
      intro i hi; exact hset i (by omega)
    · have : byte.val ≠ 255 := by
        intro h; apply ‹¬byte = core.num.U8.MAX›; apply UScalar.eq_of_val_eq; rw [hmax, h]
      subst index_mut_back_post
      refine ⟨?_, by omega⟩
      intro i hi; exact hset i (by omega)
  · intro i hi; simp at hi

/-- `get(i)` on a slice is the element at `i`, if any. -/
theorem slice_get_usize {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

/-- `is_token` reads the table: an octet is a token octet exactly when it is a `tchar`. -/
theorem is_token_spec (b : Std.U8) : dirclient.is_token b = ok (tchar b.val) := by
  apply eq_ok_of_spec
  unfold dirclient.is_token
  step with token_table_spec as ⟨a, ha⟩
  simp only [lift, bind_ok, slice_get_usize, core.option.OptionShared0T.copied, WP.spec_ok,
    Array.val_to_slice, core.convert.num.FromUsizeU8.from_val_eq]
  have hb : b.val < 256 := b.hBounds
  have hlen : a.val.length = 256 := by simp
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [core.option.Option.unwrap_or]
  rw [← ha b.val hb, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem peek_eq (c : dirclient.Cursor) : dirclient.Cursor.peek c = ok c.bytes.val[c.at.val]? := by
  simp [dirclient.Cursor.peek, slice_get_usize, core.option.OptionShared0T.copied]

/-- The octets from the cursor on, as numbers. -/
def ahead (c : dirclient.Cursor) : List Nat := nats (c.bytes.val.drop c.at.val)

theorem drop_cons_of_get {l : List Std.U8} {i : Nat} {x : Std.U8} (h : l[i]? = some x) :
    nats (l.drop i) = x.val :: nats (l.drop (i + 1)) := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  rw [List.drop_eq_getElem_cons hi]
  rfl

theorem drop_nil_of_get {l : List Std.U8} {i : Nat} (h : l[i]? = none) : nats (l.drop i) = [] := by
  rw [List.getElem?_eq_none_iff] at h
  simp [nats, List.drop_eq_nil_of_le h]

theorem val_ne_of_ne {x : Std.U8} {n : Nat} (hn : n < 256)
    (h : x = ⟨BitVec.ofNat 8 n⟩ → False) : x.val ≠ n := by
  intro hx; apply h; apply UScalar.eq_of_val_eq; rw [hx]; simp [UScalar.val]; omega

theorem val_of_eq {x : Std.U8} {n : Nat} (hn : n < 256) (h : x = ⟨BitVec.ofNat 8 n⟩) :
    x.val = n := by
  rw [h]; simp [UScalar.val]; omega

/-- `newline` reads the line terminator at the cursor as RFC 9112 §2.2 does (`lineEnd`): it moves
past CRLF or a bare LF, asks for more octets when they end at or right after a CR, and refuses
anything else without moving. -/
theorem newline_spec (c : dirclient.Cursor) :
    dirclient.Cursor.newline c ⦃ r c' =>
      match lineEnd (ahead c) with
      | .ends n => r = .Ok (.Done ()) ∧ c' = { c with «at» := c'.at } ∧ c'.at.val = c.at.val + n
      | .more => r = .Ok .Partial ∧ c' = c
      | .bad => r = .Err .NewLine ∧ c' = c ⦄ := by
  unfold dirclient.Cursor.newline
  rw [peek_eq]
  simp only [bind_ok]
  have hmax := c.bytes.property
  split
  · rename_i h
    simp [ahead, drop_nil_of_get h, lineEnd]
  · rename_i x h
    have hlt : c.at.val < c.bytes.val.length := (List.getElem?_eq_some_iff.mp h).1
    have ha := drop_cons_of_get h
    clear h
    split
    · step as ⟨i1, hi1⟩
      simp (disch := omega) [ahead, ha, lineEnd, hi1, u8_lit]
    · step as ⟨i1, i1_post⟩
      simp only [slice_get_usize, bind_ok]
      split
      · rename_i h1
        simp (disch := omega) [ahead, ha, lineEnd, drop_nil_of_get (by simpa [i1_post] using h1), u8_lit]
      · rename_i y h1
        have hb := drop_cons_of_get (by simpa [i1_post] using h1)
        have hlt2 : c.at.val + 1 < c.bytes.val.length := by
          have := (List.getElem?_eq_some_iff.mp h1).1; simp [i1_post] at this; omega
        clear h1
        split
        · have : c.at.val + 2 ≤ Usize.max := by omega
          step as ⟨i3, hi3⟩
          simp (disch := omega) [ahead, ha, hb, lineEnd, hi3, u8_lit]
        · rename_i hne
          have := val_ne_of_ne (by omega) hne
          simp (disch := omega) [ahead, ha, hb, lineEnd, this, u8_lit]
    · rename_i h10 h13
      have := val_ne_of_ne (by omega) h10
      have := val_ne_of_ne (by omega) h13
      simp [ahead, lineEnd, *]

theorem ahead_move (c : dirclient.Cursor) (a : Std.Usize) (n : Nat) (h : a.val = c.at.val + n) :
    ahead { c with «at» := a } = (ahead c).drop n := by
  simp [ahead, nats, h, List.drop_drop, List.map_drop, Nat.add_comm]

/-- After CRLF or a bare LF at the front, the empty lines left to skip are the ones after it. -/
theorem skipEmpty_lineEnd (l : List Nat) (n : Nat) (h : lineEnd l = .ends n) :
    skipEmpty l = skipEmpty (l.drop n) := by
  match l with
  | [] => simp [lineEnd] at h
  | b :: rest =>
    unfold lineEnd at h
    by_cases hb : b = 10
    · simp only [hb, ite_true] at h; cases h; subst hb; conv_lhs => unfold skipEmpty
      simp
    · by_cases hc : b = 13
      · simp only [hc] at h
        match rest with
        | [] => simp at h
        | d :: rest =>
          by_cases hd : d = 10
          · simp only [hd, ite_true] at h; cases h
            subst hc hd; conv_lhs => unfold skipEmpty
            simp
          · simp [hd] at h
      · simp [hb, hc] at h

theorem skipEmpty_more (l : List Nat) (h : lineEnd l = .more) : skipEmpty l = .more := by
  match l with
  | [] => rfl
  | b :: rest =>
    unfold lineEnd at h
    by_cases hb : b = 10
    · simp [hb] at h
    · by_cases hc : b = 13
      · match rest with
        | [] => simp [skipEmpty, hc]
        | d :: rest => by_cases hd : d = 10 <;> simp [hc, hd] at h
      · simp [hb, hc] at h

theorem skipEmpty_bad (l : List Nat) (b : Nat) (hb : b = 13 ∨ b = 10) (hl : l.head? = some b)
    (h : lineEnd l = .bad) : skipEmpty l = .error .newLine := by
  match l with
  | [] => simp at hl
  | b' :: rest =>
    simp only [List.head?_cons, Option.some.injEq] at hl
    subst hl
    unfold lineEnd at h
    rcases hb with hb | hb
    · match rest with
      | [] => simp [hb] at h
      | d :: rest =>
        by_cases hd : d = 10
        · simp [hb, hd] at h
        · simp [skipEmpty, hb, hd]
    · simp [hb] at h

theorem lineEnd_ends (l : List Nat) (n : Nat) (h : lineEnd l = .ends n) :
    1 ≤ n ∧ n ≤ l.length := by
  match l with
  | [] => simp [lineEnd] at h
  | b :: rest =>
    unfold lineEnd at h
    by_cases hb : b = 10
    · simp only [hb, ite_true] at h; cases h; simp
    · by_cases hc : b = 13
      · simp only [hc] at h
        match rest with
        | [] => simp at h
        | d :: rest =>
          by_cases hd : d = 10
          · simp only [hd, ite_true] at h; cases h; simp
          · simp [hd] at h
      · simp [hb, hc] at h

/-- The skipping of empty lines before the status line (`skipEmpty`): it asks for more octets,
refuses a bad terminator, or stops at the first octet that is neither CR nor LF. -/
theorem skip_empty_lines_spec (c : dirclient.Cursor) :
    dirclient.skip_empty_lines c ⦃ r c' => c'.bytes = c.bytes ∧
      match skipEmpty (ahead c) with
      | .more => r = .Ok .Partial
      | .error _ => r = .Err .NewLine
      | .done () rest => r = .Ok (.Done ()) ∧ ahead c' = rest ⦄ := by
  unfold dirclient.skip_empty_lines dirclient.skip_empty_lines_loop
  apply loop.spec_decr_nat (fun (d : dirclient.Cursor) => d.bytes.length - d.at.val)
    (fun d => d.bytes = c.bytes ∧ skipEmpty (ahead d) = skipEmpty (ahead c))
  · rintro d ⟨hbytes, hskip⟩
    unfold dirclient.skip_empty_lines_loop.body
    rw [peek_eq]
    simp only [bind_ok]
    split
    · rename_i h
      rw [WP.spec_ok]
      refine ⟨hbytes, ?_⟩
      rw [← hskip, ahead, drop_nil_of_get h]; rfl
    · rename_i x h
      have hlt : d.at.val < d.bytes.val.length := (List.getElem?_eq_some_iff.mp h).1
      have ha := drop_cons_of_get h
      split
      · step with newline_spec d as ⟨r, d1, hn⟩
        have hhead : (ahead d).head? = some 13 := by
          simp (disch := omega) [ahead, ha, u8_lit]
        rcases hle : lineEnd (ahead d) with n | _ | _
        · rw [hle] at hn
          obtain ⟨rfl, hd1, hat⟩ := hn
          have hn := lineEnd_ends _ _ hle
          simp only [ahead, List.length_map, List.length_drop] at hn
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
          have hb1 : d1.bytes = d.bytes := by rw [hd1]
          refine ⟨by rw [hb1, hbytes], ?_, ?_⟩
          · rw [hd1, ahead_move d d1.at n hat, ← skipEmpty_lineEnd _ _ hle, hskip]
          · rw [hb1, hat]; simp only [Slice.length] at *; omega
        · rw [hle] at hn
          obtain ⟨rfl, rfl⟩ := hn
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
          refine ⟨hbytes, ?_⟩
          rw [← hskip, skipEmpty_more _ hle]; trivial
        · rw [hle] at hn
          obtain ⟨rfl, rfl⟩ := hn
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          rw [WP.spec_ok]
          refine ⟨hbytes, ?_⟩
          rw [← hskip, skipEmpty_bad _ 13 (by simp) hhead hle]
      · step with newline_spec d as ⟨r, d1, hn⟩
        have hhead : (ahead d).head? = some 10 := by
          simp (disch := omega) [ahead, ha, u8_lit]
        rcases hle : lineEnd (ahead d) with n | _ | _
        · rw [hle] at hn
          obtain ⟨rfl, hd1, hat⟩ := hn
          have hn := lineEnd_ends _ _ hle
          simp only [ahead, List.length_map, List.length_drop] at hn
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
          have hb1 : d1.bytes = d.bytes := by rw [hd1]
          refine ⟨by rw [hb1, hbytes], ?_, ?_⟩
          · rw [hd1, ahead_move d d1.at n hat, ← skipEmpty_lineEnd _ _ hle, hskip]
          · rw [hb1, hat]; simp only [Slice.length] at *; omega
        · rw [hle] at hn
          obtain ⟨rfl, rfl⟩ := hn
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
          refine ⟨hbytes, ?_⟩
          rw [← hskip, skipEmpty_more _ hle]; trivial
        · rw [hle] at hn
          obtain ⟨rfl, rfl⟩ := hn
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          rw [WP.spec_ok]
          refine ⟨hbytes, ?_⟩
          rw [← hskip, skipEmpty_bad _ 10 (by simp) hhead hle]
      · rename_i h13 h10
        have := val_ne_of_ne (by omega) h13
        have := val_ne_of_ne (by omega) h10
        have hs : skipEmpty (ahead d) = .done () (ahead d) := by
          rw [ahead, ha]; conv_lhs => unfold skipEmpty
          simp [*]
        rw [WP.spec_ok]
        refine ⟨hbytes, ?_⟩
        rw [← hskip, hs]
        simp

  · exact ⟨rfl, rfl⟩

/-! The request -/

theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) (hi : i ≤ b.size) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h ih =>
    rw [ih (by omega)]
    have hl : i < b.data.toList.length := by rw [Array.length_toList]; exact h
    rw [List.drop_eq_getElem_cons hl, List.reverse_cons, List.append_assoc]
    have hg : b.get! i = b.data.toList[i] := by
      show b.data[i]! = _
      rw [getElem!_pos b.data i h]
      simp
    rw [hg]; rfl
  | case2 i r h =>
    have : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le this, List.append_nil]

theorem byteArray_toList (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, byteArray_toList_loop b 0 [] (Nat.zero_le _)]
  simp

theorem strBytes_toStr (s : String) (h) : strBytes (toStr s h) = s.toByteArray := by
  unfold strBytes toStr
  rw [Slice.from_val, byteArray_toList]
  simp only [List.map_map]
  have : ((fun (b : Std.U8) => UInt8.ofBitVec b.bv) ∘
      fun (x : UInt8) => (⟨⟨⟨x.toNat, x.toBitVec.isLt⟩⟩⟩ : Std.U8)) = id := by
    funext x; rfl
  rw [this, List.map_id, Array.toArray_toList]

theorem fromUTF8_toByteArray (s : String) : String.fromUTF8 s.toByteArray s.isValidUTF8 = s := by
  rfl

theorem push_str_toStr (x s : String) (h) :
    alloc.string.String.push_str x (toStr s h) = ok (x ++ s) := by
  have hv : (strBytes (toStr s h)).IsValidUTF8 := by rw [strBytes_toStr]; exact s.isValidUTF8
  simp only [alloc.string.String.push_str, hv, ↓reduceDIte]
  congr 2
  apply String.toByteArray_inj.1
  show strBytes (toStr s h) = _
  rw [strBytes_toStr]

theorem push_str_valid (x : String) (t : Str) (h : (strBytes t).IsValidUTF8) :
    alloc.string.String.push_str x t = ok (x ++ String.fromUTF8 (strBytes t) h) := by
  simp [alloc.string.String.push_str, h]

theorem octets_append (a b : String) : stringOctets (a ++ b) = stringOctets a ++ stringOctets b := by
  simp [stringOctets, String.toByteArray_append, ByteArray.data_append]

theorem octets_fromUTF8 (t : Str) (h) : stringOctets (String.fromUTF8 (strBytes t) h) = t.val := by
  simp only [stringOctets, strBytes]
  show List.map _ (List.map _ t.val).toArray.toList = _
  rw [List.toList_toArray, List.map_map]
  conv_rhs => rw [← List.map_id t.val]
  rfl

theorem nats_octets (s : String) : nats (stringOctets s) = s.toByteArray.data.toList.map UInt8.toNat := by
  simp only [nats, stringOctets, List.map_map]
  rfl

theorem octets_empty : stringOctets "" = [] := by rfl

theorem into_bytes_ok (s : String) (h : (stringOctets s).length ≤ Usize.max) :
    alloc.string.String.into_bytes s = ok (alloc.vec.Vec.from (stringOctets s) h) := by
  simp [alloc.string.String.into_bytes, h]

/-- The UTF-8 octets of a string, as numbers. -/
def utf8 (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

theorem nats_append (a b : List Std.U8) : nats (a ++ b) = nats a ++ nats b := List.map_append

theorem into_bytes_spec (s : String) (l : List Nat) (h : nats (stringOctets s) = l)
    (hlen : l.length ≤ Usize.max) :
    alloc.string.String.into_bytes s ⦃ v => nats v.val = l ⦄ := by
  have : (stringOctets s).length ≤ Usize.max := by
    rw [← h] at hlen; simpa [nats] using hlen
  rw [into_bytes_ok s this, WP.spec_ok, alloc.vec.Vec.from_val, h]

theorem request_form (p : List Nat) (anonymized : Bool) (ims : Option (List Nat)) :
    request p anonymized ims = utf8 "GET " ++ (p ++ (utf8 " HTTP/1.0\r\naccept-encoding: " ++
      (utf8 (if anonymized then "deflate, identity" else "deflate, identity, x-zstd") ++
      (utf8 "\r\n" ++ match ims with
        | none => utf8 "\r\n"
        | some d => utf8 "if-modified-since: " ++ (d ++ (utf8 "\r\n" ++ utf8 "\r\n")))))) := by
  cases anonymized <;> cases ims <;>
    simp only [request, message, requestLine, fieldLine, List.map, List.flatten, List.append_eq, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil, ite_true, ite_false, Bool.false_eq_true] <;>
    rfl

/-- `request` writes `Spec.Http.request`: the request line `GET <path> HTTP/1.0`, the
Accept-Encoding line, the If-Modified-Since line when a date is given, and the empty line, as
octets. Its `&str` arguments are valid UTF-8, as every Rust `&str` is, and the request fits in
memory. -/
theorem request_spec (path : Str) (anonymized : Bool) (ims : Option Str)
    (hpath : (strBytes path).IsValidUTF8)
    (hims : ∀ d, ims = some d → (strBytes d).IsValidUTF8)
    (hlen : (request (nats path.val) anonymized (ims.map fun d => nats d.val)).length ≤ Usize.max) :
    dirclient.request path anonymized ims ⦃ v =>
      nats v.val = request (nats path.val) anonymized (ims.map fun d => nats d.val) ⦄ := by
  unfold dirclient.request dirclient.ACCEPT_ENCODING dirclient.ACCEPT_ENCODING_ANONYMIZED
  simp only [alloc.string.String.new, push_str_toStr, push_str_valid _ _ hpath, bind_ok]
  cases anonymized <;> cases ims <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  all_goals try (rename_i d; simp only [push_str_valid _ _ (hims d rfl), bind_ok])
  all_goals apply into_bytes_spec _ _ _ hlen
  all_goals simp only [octets_append, octets_fromUTF8, octets_empty, nats_append, nats_octets,
    List.append_assoc, List.nil_append, Option.map, request_form, ite_true, ite_false,
    Bool.false_eq_true]
  all_goals rfl

end AnonRpcTor.Proofs
