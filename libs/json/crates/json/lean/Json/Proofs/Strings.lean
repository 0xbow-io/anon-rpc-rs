/-
The string reads (`text_string`, `escaped_string`, `unescape`), proved on the extracted code: on a
UTF-8 source, a string read that answers `Ok` has read a string of the grammar, and its result is
the UTF-8 the string's characters stand for, escapes decoded.
-/
module
public import Json.Proofs.Parser
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-! ## A `String`'s octets -/

theorem utf8_append (s t : String) : utf8 (s ++ t) = utf8 s ++ utf8 t := by
  simp [utf8, String.toByteArray_append, ByteArray.data_append]

theorem utf8_push (s : String) (c : Char) :
    utf8 (s.push c) = utf8 s ++ utf8 (String.singleton c) := by
  rw [String.push_eq_append, utf8_append]

theorem utf8_empty : utf8 "" = [] := by
  simp [utf8]

theorem stringOf_utf8 {t : Str} {u : String} (h : stringOf t = some u) : utf8 u = t.val := by
  unfold stringOf String.fromUTF8? at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    subst h
    exact utf8.utf8_fromUTF8 hv
  · cases h

theorem push_str_valid (s : String) {t : Str} (hv : utf8.Valid t.val) :
    ∃ u, alloc.string.String.push_str s t = ok u ∧ utf8 u = utf8 s ++ t.val := by
  obtain ⟨v, hv1, hv2⟩ := utf8.stringOf_valid hv
  exact ⟨s ++ v, by simp [alloc.string.String.push_str, hv1], by rw [utf8_append, hv2]⟩

theorem len_of_utf8 (s : String) (h : (utf8 s).length ≤ Usize.max) :
    ∃ t, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok t ∧ t.val = utf8 s := by
  refine ⟨_, rfl, ?_⟩
  simp [Slice.from_val, List.take_of_length_le h]

theorem stringOf_of_utf8 (s : String) {t : Str} (h : t.val = utf8 s) : stringOf t = some s := by
  unfold stringOf String.fromUTF8?
  have hb : bytesOf t.val = s.toByteArray := by
    rw [h]; apply ByteArray.ext
    simp only [utf8.bytesOf_data, utf8, List.map_map]
    simp [Function.comp_def]
  rw [dif_pos (by rw [hb]; exact s.isValidUTF8)]
  congr 1
  apply String.toByteArray_inj.mp
  exact hb

/-! ## UTF-8 positions in the source -/

theorem span_getElem {src : Slice Std.U8} {i j : Std.Usize} {t : Text} (h : Span src i t j) {k : Nat}
    (hk : k < t.length) : src.val[i.val + k]? = t[k]? := by
  have := congrArg (·[k]?) h.1
  simp only [rest, List.getElem?_drop] at this
  rw [this, List.getElem?_append_left hk]

/-- The position after an ASCII octet starts a character or ends the text. -/
theorem valid_past {src : Slice Std.U8} (hv : utf8.Valid src.val) {i j : Std.Usize} {t : Text}
    (h : Span src i t j) (ht : t ≠ []) (ha : ∀ b ∈ t, b.val < 0x80) :
    (⟨j.val⟩ : String.Pos.Raw).IsValid (utf8.str hv) := by
  have hl : 0 < t.length := List.length_pos_iff.mpr ht
  have hg := span_getElem h (k := t.length - 1) (by omega)
  have hj := h.2
  have hlt : i.val + (t.length - 1) < src.val.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem (by omega)] at hg
    cases hg
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (by omega)] at hg
  have := utf8.valid_after_ascii hv hlt (by
    rw [Option.some.inj hg]; exact ha _ (List.getElem_mem _))
  rwa [show i.val + (t.length - 1) + 1 = j.val by omega] at this

/-- A position at an ASCII octet, or at the end, starts a character or ends the text. -/
theorem valid_at {src : Slice Std.U8} (hv : utf8.Valid src.val) {j : Std.Usize}
    (hj : j.val ≤ src.val.length) (ha : ∀ b ∈ (scan.rest src j).head?, b.val < 0x80) :
    (⟨j.val⟩ : String.Pos.Raw).IsValid (utf8.str hv) := by
  cases hr : scan.rest src j with
  | nil =>
    have : j.val = src.val.length := by
      have := congrArg List.length hr; simp [scan.rest] at this; omega
    rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte]
    left; ext; simp [this, utf8.str_size]
  | cons b r =>
    obtain ⟨hl, hb⟩ := rest_getElem hr
    exact utf8.valid_ascii hv hl (by rw [hb]; exact ha b (by simp [hr]))

/-- `slice` between two character starts cuts out exactly the octets between them. -/
theorem slice_valid {p : Parser} (hv : utf8.Valid p.src.val) {a e : Std.Usize}
    (hae : a.val ≤ e.val) (he : e.val ≤ p.src.val.length)
    (ha : (⟨a.val⟩ : String.Pos.Raw).IsValid (utf8.str hv))
    (hve : (⟨e.val⟩ : String.Pos.Raw).IsValid (utf8.str hv)) :
    ∃ t, Parser.slice p a e = ok t ∧ t.val = p.src.val.extract a.val e.val ∧ utf8.Valid t.val := by
  have hba := utf8.boundary_of_valid hv ha
  have hbe := utf8.boundary_of_valid hv hve
  unfold Parser.slice
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
    bind_ok, strRange]
  rw [ite_eq_left ⟨hae, he, hba, hbe⟩]
  have hx : (Slice.from ((p.src.val.drop a.val).take (e.val - a.val)) (by
      have := p.src.property; simp only [List.length_take, List.length_drop]; omega) :
      Slice Std.U8).val = p.src.val.extract a.val e.val := by
    simp [Slice.from_val, List.extract]
  refine ⟨_, by simp only [core.option.Option.unwrap_or_default], hx, ?_⟩
  rw [hx]; exact utf8.valid_between hv hae he ha hve

theorem extract_span {src : Slice Std.U8} {i j : Std.Usize} {s : Text} (h : Span src i s j) :
    src.val.extract i.val j.val = s := by
  have h1 := h.1
  have h2 := h.2
  simp only [List.extract, scan.rest] at h1 ⊢
  rw [h1, h2, Nat.add_sub_cancel_left, List.take_left' rfl]

/-! ## Escapes -/

theorem decodes_ascii {t c} (h : Decodes t c) : ∀ b ∈ t, b.val < 0x80 := by
  have hex : ∀ {g n}, Hex4 g n → ∀ b ∈ g, b.val < 0x80 := by
    rintro g n ⟨a, b, c, d, x, y, z, w, rfl, h1, h2, h3, h4, -⟩ e he
    have hx : ∀ {b x}, hexValue b = some x → b.val < 0x80 := by
      intro b x hb; unfold hexValue at hb; repeat' split at hb
      all_goals first | omega | cases hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    exacts [hx h1, hx h2, hx h3, hx h4]
  cases h with
  | simple h =>
    intro b hb
    simp only [List.mem_singleton] at hb; subst hb
    unfold simpleEscape at h; repeat' split at h
    all_goals first | omega | cases h
  | basic h _ =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · decide
    · exact hex h b hb
  | pair h1 h2 _ _ _ _ =>
    intro b hb
    simp only [List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | rfl | rfl | hb
    · decide
    · exact hex h1 b hb
    · decide
    · decide
    · exact hex h2 b hb

theorem decodes_ne_nil {t c} (h : Decodes t c) : t ≠ [] := by
  cases h <;> simp

theorem decodes_chars {e c t} (h : Decodes e c) (ht : Chars t) : Chars (0x5C#u8 :: (e ++ t)) := by
  cases h with
  | simple h => exact .escape (.inl ⟨_, _, rfl, h⟩) ht
  | basic h _ => exact .escape (.inr ⟨_, _, rfl, h⟩) ht
  | pair h1 h2 _ _ _ _ =>
    have := Chars.escape (.inr ⟨_, _, rfl, h1⟩) (Chars.escape (.inr ⟨_, _, rfl, h2⟩) ht)
    simpa using this

theorem _root_.json.rfc8259.Unescapes.chars {cs d} (h : Unescapes cs d) : Chars cs := by
  induction h with
  | nil => exact .nil
  | plain h1 h2 h3 _ ih => exact .unescaped h1 h2 h3 ih
  | escape he _ ih => exact decodes_chars he ih

theorem _root_.json.rfc8259.Unescapes.clean_append {s t d} (hs : Clean s) (h : Unescapes t d) :
    Unescapes (s ++ t) (s ++ d) := by
  induction s with
  | nil => exact h
  | cons b s ih =>
    have hb := hs b (by simp)
    rw [stops_iff] at hb
    exact .plain (by omega) (by omega) (by omega) (ih fun x hx => hs x (by simp [hx]))

theorem stops_ascii {b : Std.U8} (h : Stops b = true) : b.val < 0x80 := by
  rw [stops_iff] at h; omega

theorem and_127 {x : Std.U8} (h : x.val < 128) : (x &&& 127#u8).val = x.val := by
  rw [UScalar.val_and]
  show x.val &&& 127 = x.val
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem cast_u8 {x : Std.U32} (h : x.val ≤ UScalar.max .U8) : (UScalar.cast .U8 x).val = x.val := by
  simp only [UScalar.cast_val_eq]; rw [Nat.mod_eq_of_lt (by scalar_tac)]

/-! ## `unescape` -/

/-- `unescape` reads a string's characters up to and through its closing quotation mark into `out`,
each escape decoded, and leaves the parser just past them. -/
theorem unescape_sound {src : Str} (fits : Fits src) (hv : utf8.Valid src.val) :
    ∀ (n : Nat) (p : Parser) (out : String) (q : Parser) (out' : String),
      p.src = src → src.val.length - p.pos.val = n → p.pos.val ≤ src.val.length →
      Parser.unescape_loop p.src p.pos p.remaining_depth p.content p.skip_key p.strict p.store
        p.ignored out = ok (.Ok (), q, out') →
      q = { p with pos := q.pos } ∧ ∃ cs d, Span src p.pos (cs ++ [0x22#u8]) q.pos ∧
        Unescapes cs d ∧ utf8 out' = utf8 out ++ d := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p out q out' hsrc hn hi h
  subst hsrc
  unfold Parser.unescape_loop at h
  rw [loop_unfold] at h
  obtain ⟨r, hb, h⟩ := bind_eq_ok h
  unfold Parser.unescape_loop.body at hb
  simp only [byte_eq, bind_ok] at hb
  cases hr : scan.rest p.src p.pos with
  | nil =>
    rw [hr] at hb
    simp only [List.head?_nil] at hb
    obtain ⟨e, -, hb⟩ := bind_eq_ok hb
    rw [Result.ok.injEq] at hb; subst hb
    simp at h
  | cons b rr =>
    rw [hr] at hb
    simp only [List.head?_cons] at hb
    split at hb
    · -- the closing quotation mark
      obtain ⟨k, hk, hs, -⟩ := advance_one fits hr
      rw [hk, bind_ok, Result.ok.injEq] at hb; subst hb
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨rfl, [], [], by simp only [List.nil_append]; exact hs, .nil, by simp⟩
    · -- an escape
      obtain ⟨k, hk, hs1, hr1⟩ := advance_one fits hr
      obtain ⟨res, hres, hsound⟩ := escape_sound (src := p.src) (i := k) fits
      simp only [as_bytes_bind, hk, bind_ok, hres] at hb
      cases res with
      | Err e =>
        obtain ⟨⟨e', p'⟩, -, hb⟩ := bind_eq_ok hb
        simp only [Result.ok.injEq, uncurry_apply_pair] at hb; subst hb
        simp at h
      | Ok pe =>
        obtain ⟨point, fin⟩ := pe
        obtain ⟨t, hst, hdec⟩ := hsound point fin rfl
        simp only [uncurry_apply_pair] at hb
        obtain ⟨r1, hr1, hb⟩ := bind_eq_ok hb
        obtain ⟨out1, hout1, hb⟩ := bind_eq_ok hb
        have hout1 : out1 = out.push (Char.ofNat point.val) := by
          have hc := decodes_valid hdec
          have fallback : ∀ {o : String}, (do
              let o2 ← core.char.methods.Char.from_u32 point
              let c ← core.char.methods.Char.REPLACEMENT_CHARACTER
              let c1 ← lift (core.option.Option.unwrap_or o2 c)
              alloc.string.String.push out c1 : Result String) = ok o →
              o = out.push (Char.ofNat point.val) := by
            intro o ho
            simp [core.char.methods.Char.from_u32, hc, core.char.methods.Char.REPLACEMENT_CHARACTER,
              alloc.string.String.push, core.option.Option.unwrap_or, lift] at ho
            exact ho.symm
          simp only [U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from,
            core.num.tryFromUScalar] at hr1
          split at hr1
          · rename_i hle
            rw [Result.ok.injEq] at hr1; subst hr1
            simp only at hout1
            simp only [bind_ok, core.num.U8.is_ascii] at hout1
            split at hout1
            · rename_i ha
              have hv := cast_u8 hle
              have hlt : (UScalar.cast .U8 point).val < 128 := by simpa using ha
              simp only [lift, bind_ok, Char.Insts.CoreConvertFromU8.from,
                alloc.string.String.push, Result.ok.injEq] at hout1
              rw [← hout1, and_127 hlt, hv]
            · exact fallback hout1
          · rw [Result.ok.injEq] at hr1; subst hr1
            simp only at hout1
            exact fallback hout1
        subst hout1
        have hle : fin.val ≤ p.src.val.length := hst.le (hs1.le hi)
        have hlt : p.pos.val < fin.val := by have := hs1.2; have := hst.2; simp at *; omega
        have hpast := valid_past hv hst (decodes_ne_nil hdec) (decodes_ascii hdec)
        let o2 := (scan.rest p.src fin).head?
        by_cases hnext : o2 = some 0x5C#u8
        · have he : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
              (scan.rest p.src fin).head? (some (⟨92#8⟩ : Std.U8)) = ok true := by
            simp only [o2] at hnext; rw [hnext]; rfl
          simp only [he, bind_ok, ite_true, Result.ok.injEq] at hb
          subst hb
          simp only at h
          obtain ⟨hq, cs, d, hsp, hun, hout⟩ := ih (p.src.val.length - fin.val) (by omega) { p with pos := fin }
            (out.push (Char.ofNat point.val)) q out' rfl rfl hle h
          refine ⟨by rw [hq], 0x5C#u8 :: (t ++ cs), charOctets point.val ++ d, ?_, .escape hdec hun, ?_⟩
          · have := hs1.trans (hst.trans hsp)
            simp only [List.singleton_append, List.nil_append, List.cons_append, List.append_assoc] at this ⊢
            exact this
          · rw [hout, utf8_push]; simp [charOctets]
        · have he : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
              (scan.rest p.src fin).head? (some (⟨92#8⟩ : Std.U8)) = ok false := by
            simp only [o2] at hnext
            cases hh : (scan.rest p.src fin).head? with
            | none => rfl
            | some x =>
              rw [hh] at hnext
              simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
              simp only [Option.some.injEq] at hnext
              simp only [core.cmp.PartialEqU8, Result.ok.injEq]
              simp only [core.cmp.impls.PartialEqU8.eq, decide_eq_false_iff_not]
              exact hnext
          simp only [he, bind_ok, Bool.false_eq_true, ite_false] at hb
          obtain ⟨s, j, hj, hsj, hclean, hstop⟩ := escape_at_total fits hle
          have hlej : j.val ≤ p.src.val.length := hsj.le hle
          obtain ⟨sl, hsl, hslv, hslu⟩ := slice_valid (p := { p with pos := j }) hv
            (by have := hsj.2; omega) hlej hpast
            (valid_at hv hlej (by
              intro x hx
              exact stops_ascii (by
                have := hstop x hx; simpa using this)))
          obtain ⟨out2, hout2, hu2⟩ := push_str_valid (out.push (Char.ofNat point.val)) hslu
          simp only [Parser.skip_to_escape, as_bytes_bind, hj, bind_ok, hsl, hout2,
            Result.ok.injEq] at hb
          subst hb
          simp only at h
          obtain ⟨hq, cs, d, hsp, hun, hout⟩ := ih (p.src.val.length - j.val) (by have := hsj.2; omega) { p with pos := j }
            out2 q out' rfl rfl hlej h
          have hsl' : sl.val = s := by rw [hslv]; exact extract_span hsj
          refine ⟨by rw [hq], 0x5C#u8 :: (t ++ (s ++ cs)), charOctets point.val ++ (s ++ d), ?_,
            .escape hdec (.clean_append hclean hun), ?_⟩
          · have := hs1.trans (hst.trans (hsj.trans hsp))
            simp only [List.singleton_append, List.nil_append, List.cons_append, List.append_assoc] at this ⊢
            exact this
          · rw [hout, hu2, hsl', utf8_push]; simp [charOctets]
    · -- any other octet
      obtain ⟨k, hk, -, -⟩ := advance_one fits hr
      rw [hk, bind_ok] at hb
      obtain ⟨e, -, hb⟩ := bind_eq_ok hb
      rw [Result.ok.injEq] at hb; subst hb
      simp at h

/-! ## `escaped_string` and `text_string` -/

theorem span_one {src : Slice Std.U8} {i j : Std.Usize} {b r} (h : scan.rest src i = b :: r)
    (hj : j.val = i.val + 1) : Span src i [b] j := by
  refine ⟨?_, by simp [hj]⟩
  have : scan.rest src j = r := by
    simp only [scan.rest, hj, ← List.drop_drop]
    show (scan.rest src i).drop 1 = r
    rw [h]; rfl
  rw [this, h]; rfl

theorem take_default (scratch : read.Scratch) :
    core.mem.take alloc.string.String.Insts.CoreDefaultDefault scratch = ok (scratch, "") := by
  simp [core.mem.take, alloc.string.String.Insts.CoreDefaultDefault,
    alloc.string.String.Insts.CoreDefaultDefault.default]

/-- The escaped read: from `start`, past a string's clean octets `s` up to the parser's position, it
reads the rest of the string through its closing quotation mark, and answers the string the
characters stand for. -/
theorem escaped_string_sound {p q : Parser} {start : Std.Usize} {s : Text} {val : String}
    (fits : Fits p.src) (hv : utf8.Valid p.src.val) (hp : p.Plain)
    (hst : (⟨start.val⟩ : String.Pos.Raw).IsValid (utf8.str hv)) (hspan : Span p.src start s p.pos)
    (hs : Clean s) (hi : p.pos.val ≤ p.src.val.length)
    (hstop : Stopped (fun b => ¬ Stops b = true) (scan.rest p.src p.pos))
    (h : Parser.escaped_string p start = ok (.Ok val, q)) :
    q.src = p.src ∧ q.Plain ∧ ∃ cs d, Span p.src start (cs ++ [0x22#u8]) q.pos ∧ Unescapes cs d ∧
      utf8 val = d ∧ q.poolsOf = p.poolsOf := by
  obtain ⟨⟨scratch, pools, hstore⟩, hc, ht, hk⟩ := hp
  unfold Parser.escaped_string at h
  simp only [hstore, take_default, bind_ok, uncurry_apply_pair, alloc.string.String.clear] at h
  have hle : start.val ≤ p.pos.val := by have := hspan.2; omega
  have hpos := valid_at hv hi (by
    intro x hx
    exact stops_ascii (by have := hstop x hx; simpa using this))
  obtain ⟨t, htk, htv, htu⟩ := slice_valid (p := { p with store := .Text "" pools }) hv hle hi hst hpos
  obtain ⟨u, hu, hu'⟩ := push_str_valid "" htu
  rw [htk, bind_ok, hu, bind_ok] at h
  obtain ⟨⟨r, p1, out3⟩, hun, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r with
  | Err e =>
    obtain ⟨p2, -, h⟩ := bind_eq_ok h
    simp at h
  | Ok x =>
    obtain ⟨hq1, cs, d, hsp, hd, hout⟩ := unescape_sound fits hv _ { p with store := .Text "" pools } u
      p1 out3 rfl rfl hi hun
    have hts : t.val = s := by rw [htv]; exact extract_span hspan
    have hval : utf8 out3 = s ++ d := by rw [hout, hu', utf8_empty, List.nil_append, hts]
    have hp1 : p1.src = p.src ∧ p1.Plain := by
      rw [hq1]; exact ⟨rfl, ⟨_, _, rfl⟩, hc, ht, hk⟩
    have hres : ∀ q' : Parser, q'.src = p.src → q'.Plain → q'.pos = p1.pos → val = out3 →
        q'.poolsOf = some pools →
        q'.src = p.src ∧ q'.Plain ∧ ∃ cs d, Span p.src start (cs ++ [0x22#u8]) q'.pos ∧
          Unescapes cs d ∧ utf8 val = d ∧ q'.poolsOf = p.poolsOf := by
      intro q' h1 h2 h3 h4 h5
      refine ⟨h1, h2, s ++ cs, s ++ d, ?_, .clean_append hs hd, by rw [h4, hval],
        by rw [h5]; simp [Parser.poolsOf, hstore]⟩
      have := hspan.trans hsp
      rw [h3]; simpa using this
    simp only at h
    obtain ⟨i, hi', h⟩ := bind_eq_ok h
    split at h
    · simp only [alloc.string.String.shrink_to_fit, bind_ok, Result.ok.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hres _ hp1.1 hp1.2 rfl rfl (by rw [hq1]; rfl)
    · rename_i hsmall
      have hlen : (utf8 out3).length ≤ Usize.max := by
        simp only [alloc.string.String.len, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
          bind_ok, Result.ok.injEq] at hi'
        have e1 : read.SCRATCH_HANDOFF.val = 4096 := by unfold read.SCRATCH_HANDOFF; rfl
        have hi4 : i.val < 4096 := by
          have : ¬ (read.SCRATCH_HANDOFF.val ≤ i.val) := hsmall
          omega
        have hiv : i.val = (List.take Usize.max (utf8 out3)).length := by
          rw [← hi']; simp [Slice.len]
        have : 4096 ≤ Usize.max := by
          rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
        rw [List.length_take] at hiv
        omega
      obtain ⟨t', ht', ht'v⟩ := len_of_utf8 out3 hlen
      simp only [alloc.string.String.as_str, ht', bind_ok,
        Str.Insts.AllocBorrowToOwnedString.to_owned, stringOf_of_utf8 out3 ht'v] at h
      obtain ⟨p2, hk2, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hq1] at hk2
      simp only [Parser.keep_scratch] at hk2
      simp only [alloc.string.String.capacity, alloc.string.String.len,
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, utf8_empty, bind_ok] at hk2
      simp only [massert, List.take_nil] at hk2
      rw [if_pos (by rfl), bind_ok, Result.ok.injEq] at hk2
      subst hk2
      exact hres _ rfl ⟨⟨_, _, rfl⟩, hc, ht, hk⟩ rfl rfl rfl

/-- What a string read answers, as octets. -/
def cowText : alloc.borrow.Cow Str String → Text
  | .Borrowed t => t.val
  | .Owned s => utf8 s

/-- `text_string`, at a quotation mark, reads a string of the grammar and answers the octets its
characters stand for: lent where it holds no escape, else a new string. -/
theorem text_string_sound {p q : Parser} {cow r} (fits : Fits p.src) (hv : utf8.Valid p.src.val)
    (hp : p.Plain) (hq : scan.rest p.src p.pos = 0x22#u8 :: r)
    (h : Parser.text_string p = ok (.Ok cow, q)) :
    q.src = p.src ∧ q.Plain ∧ ∃ cs d, Span p.src p.pos (0x22#u8 :: (cs ++ [0x22#u8])) q.pos ∧
      Unescapes cs d ∧ cowText cow = d ∧ (∀ t, cow = .Borrowed t → utf8.Valid t.val) ∧
      q.poolsOf = p.poolsOf := by
  obtain ⟨start, s, j, hsj, hst, hc, hstop, hcase⟩ := text_string_ok fits hv hq h
  have hs1 : Span p.src p.pos [0x22#u8] start := span_one hq hst
  rcases hcase with ⟨t, rfl, htv, htu, hspan, hq'⟩ | ⟨-, val, rfl, he⟩
  · rw [hq']
    obtain ⟨-, hd⟩ := clean_unescapes hc
    exact ⟨rfl, hp, s, s, hspan, hd, htv, (fun t' ht' => by cases ht'; rw [← htv] at htu; exact htu), rfl⟩
  · have hi : p.pos.val < p.src.val.length := lt_of_rest hq
    have hstv := valid_past hv hs1 (by simp) (by simp)
    obtain ⟨h1, h2, cs, d, hsp, hd, hval, hpools⟩ := escaped_string_sound (p := { p with pos := j })
      fits hv hp hstv hsj hc (hsj.le (by omega)) hstop he
    refine ⟨h1, h2, cs, d, ?_, hd, hval, (fun t ht => by cases ht), hpools⟩
    have := hs1.trans hsp
    simpa using this

end json.read
