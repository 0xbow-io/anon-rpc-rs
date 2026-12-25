/-
Completeness of the string reader, RFC 8259 section 7: `text_string` reads every string whose
characters stand for UTF-8 octets, and a key read through it dereferences to those octets.
-/
module
public import Json.Proofs.ValueAccept
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- A string's characters split into a clean run and the rest, which starts at an octet that
stops a string (its closing quotation mark at the latest). -/
theorem str_split {t d : Text} (h : Unescapes t d) (r : Text) :
    ∃ s t' d', t = s ++ t' ∧ Clean s ∧ Unescapes t' d' ∧
      Stopped (fun b => ¬ Stops b = true) (t' ++ 0x22#u8 :: r) := by
  induction h with
  | nil =>
    refine ⟨[], [], [], rfl, (fun _ h => by cases h), .nil, ?_⟩
    intro b hb
    simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb; show ¬¬ Stops _ = true; rw [not_not, stops_iff]; right; left; rfl
  | plain h1 h2 h3 _ ih =>
    obtain ⟨s, t', d', rfl, hc, hu, hs⟩ := ih
    refine ⟨_ :: s, t', d', rfl, ?_, hu, hs⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [stops_iff]; omega
    · exact hc x hx
  | escape he hu _ =>
    refine ⟨[], _, _, rfl, (fun _ h => by cases h), .escape he hu, ?_⟩
    intro b hb
    simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb; show ¬¬ Stops _ = true; rw [not_not, stops_iff]; right; right; rfl

/-- `unescape` reads a string's remaining characters, at a stop, through its closing quotation mark:
every escape the grammar decodes is decoded. -/
theorem str_loop_ok {src : Str} (fits : Fits src) (hv : utf8.Valid src.val) :
    ∀ (n : Nat) (p : Parser) (out : String) (cs r d : Text),
      p.src = src → src.val.length - p.pos.val = n →
      scan.rest p.src p.pos = cs ++ 0x22#u8 :: r → Unescapes cs d →
      Stopped (fun b => ¬ Stops b = true) (cs ++ 0x22#u8 :: r) →
      ∃ q out', Parser.unescape_loop p.src p.pos p.remaining_depth p.content p.skip_key p.strict
        p.store p.ignored out = ok (.Ok (), q, out') := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro p out cs r d hsrc hn hr hu hstop
  subst hsrc
  have hi : p.pos.val ≤ p.src.val.length := by
    have := lt_of_rest (b := (cs ++ 0x22#u8 :: r).head (by simp)) (r := (cs ++ 0x22#u8 :: r).tail)
      (by rw [hr]; simp)
    omega
  unfold Parser.unescape_loop
  rw [loop_unfold]
  cases hu with
  | nil =>
    simp only [List.nil_append] at hr
    obtain ⟨k, hk, -, -⟩ := advance_one fits hr
    have hb : Parser.unescape_loop.body p.src p.pos p.remaining_depth p.content p.skip_key
        p.strict p.store p.ignored out = ok (done (.Ok (), { p with pos := k }, out)) := by
      unfold Parser.unescape_loop.body
      simp only [byte_eq, bind_ok]
      rw [hr]
      simp only [List.head?_cons]
      split
      · rw [hk, bind_ok]
      · next heq => exact absurd heq (by decide)
      · next h1 _ => exact absurd rfl h1
    exact ⟨{ p with pos := k }, out, by simp only [hb, bind_ok]⟩
  | @plain b _ _ h1 h2 h3 _ =>
    exfalso
    have := hstop b (by simp)
    simp only [not_not, stops_iff] at this
    omega
  | @escape e c t d' hdec hun =>
    have hr' : scan.rest p.src p.pos = 0x5C#u8 :: (e ++ (t ++ 0x22#u8 :: r)) := by
      rw [hr]; simp
    obtain ⟨k, hk, hs1, hr1⟩ := advance_one fits hr'
    obtain ⟨v, j, hesc, hvc, hsj⟩ := escape_complete fits hr1 hdec
    have hrj : scan.rest p.src j = t ++ 0x22#u8 :: r := by
      have := hsj.1; rw [hr1] at this; exact (List.append_cancel_left this).symm
    have hc : v.val.isValidChar := hvc ▸ decodes_valid hdec
    have hkj : p.pos.val < j.val := by have := hs1.2; have := hsj.2; simp at *; omega
    have hjl : j.val ≤ p.src.val.length := by
      have := congrArg List.length hrj; simp [scan.rest] at this; omega
    have hpast := valid_past hv hsj (decodes_ne_nil hdec) (decodes_ascii hdec)
    have hpre : Parser.unescape_loop.body p.src p.pos p.remaining_depth p.content p.skip_key
        p.strict p.store p.ignored out = (do
          let b2 ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
            (scan.rest p.src j).head? (some 92#u8)
          if b2 then ok (cont (p.src, j, p.remaining_depth, p.content, p.skip_key, p.strict, p.store,
            p.ignored, out.push (Char.ofNat v.val)))
          else do
            let self ← Parser.skip_to_escape { p with pos := j }
            let s3 ← Parser.slice self j self.pos
            let out2 ← alloc.string.String.push_str (out.push (Char.ofNat v.val)) s3
            ok (cont (self.src, self.pos, self.remaining_depth, self.content, self.skip_key,
              self.strict, self.store, self.ignored, out2))) := by
      unfold Parser.unescape_loop.body
      simp only [byte_eq, bind_ok]
      rw [hr']
      simp only [List.head?_cons]
      split
      · next heq => exact absurd heq (by decide)
      · simp only [as_bytes_bind, hk, bind_ok, hesc, uncurry_apply_pair]
        have fallback : (do
            let o2 ← core.char.methods.Char.from_u32 v
            let c ← core.char.methods.Char.REPLACEMENT_CHARACTER
            let c1 ← lift (core.option.Option.unwrap_or o2 c)
            alloc.string.String.push out c1 : Result String) = ok (out.push (Char.ofNat v.val)) := by
          simp [core.char.methods.Char.from_u32, hc, core.char.methods.Char.REPLACEMENT_CHARACTER,
            alloc.string.String.push, core.option.Option.unwrap_or, lift]
        obtain ⟨r1, hr1⟩ : ∃ r1, U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from v = ok r1 := by
          simp only [U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar]
          split <;> exact ⟨_, rfl⟩
        rw [hr1, bind_ok]
        cases r1 with
        | Ok byte =>
          simp only [U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from,
            core.num.tryFromUScalar] at hr1
          split at hr1
          · rename_i hle
            rw [Result.ok.injEq, core.result.Result.Ok.injEq] at hr1
            subst hr1
            simp only [bind_ok, core.num.U8.is_ascii]
            split
            · rename_i ha
              have hv := cast_u8 hle
              have hlt : (UScalar.cast .U8 v).val < 128 := by simpa using ha
              simp only [lift, bind_ok, Char.Insts.CoreConvertFromU8.from, alloc.string.String.push]
              rw [and_127 hlt, hv]
            · rw [fallback, bind_ok]
          · simp at hr1
        | Err _ =>
          simp only
          rw [fallback, bind_ok]
      · next _ h2 => exact absurd rfl h2
    by_cases hnext : (scan.rest p.src j).head? = some 0x5C#u8
    · have he : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
          (scan.rest p.src j).head? (some 92#u8) = ok true := by
        rw [hnext]; rfl
      have hb : Parser.unescape_loop.body p.src p.pos p.remaining_depth p.content p.skip_key
          p.strict p.store p.ignored out = ok (cont (p.src, j, p.remaining_depth, p.content,
            p.skip_key, p.strict, p.store, p.ignored, out.push (Char.ofNat v.val))) := by
        rw [hpre, he, bind_ok]; rfl
      have hstopj : Stopped (fun b => ¬ Stops b = true) (t ++ 0x22#u8 :: r) := by
        rw [← hrj]
        intro b hb
        rw [hnext] at hb
        cases hb
        show ¬¬ Stops _ = true
        rw [not_not, stops_iff]; right; right; rfl
      obtain ⟨q, out', hq⟩ := ih (p.src.val.length - j.val) (by omega) { p with pos := j }
        (out.push (Char.ofNat v.val)) t r d' rfl rfl hrj hun hstopj
      exact ⟨q, out', by simp only [hb, bind_ok]; exact hq⟩
    · have he : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
          (scan.rest p.src j).head? (some 92#u8) = ok false := by
        cases hh : (scan.rest p.src j).head? with
        | none => rfl
        | some x =>
          rw [hh] at hnext
          simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
          simp only [Option.some.injEq] at hnext
          simp only [Result.ok.injEq]
          simp only [core.cmp.impls.PartialEqU8.eq, decide_eq_false_iff_not]
          exact hnext
      obtain ⟨s0, t', d'', rfl, hclean, hun', hstop'⟩ := str_split hun r
      obtain ⟨j2, hj2, hsj2, hrj2⟩ := escape_at_complete fits hjl (by rw [hrj]; simp) hclean hstop'
      have hlej : j2.val ≤ p.src.val.length := hsj2.le hjl
      obtain ⟨sl, hsl, -, hslu⟩ := slice_valid (p := { p with pos := j2 }) hv
        (by have := hsj2.2; omega) hlej hpast
        (valid_at hv hlej (by
          intro x hx
          rw [hrj2] at hx
          exact stops_ascii (by have := hstop' x hx; simpa using this)))
      obtain ⟨out2, hout2, -⟩ := push_str_valid (out.push (Char.ofNat v.val)) hslu
      have hb : Parser.unescape_loop.body p.src p.pos p.remaining_depth p.content p.skip_key
          p.strict p.store p.ignored out = ok (cont (p.src, j2, p.remaining_depth, p.content,
            p.skip_key, p.strict, p.store, p.ignored, out2)) := by
        rw [hpre, he, bind_ok]
        simp only [Bool.false_eq_true, ite_false]
        simp only [Parser.skip_to_escape, as_bytes_bind, hj2, bind_ok, hsl, hout2]
      obtain ⟨q, out', hq⟩ := ih (p.src.val.length - j2.val) (by have := hsj2.2; omega)
        { p with pos := j2 } out2 t' r d'' rfl rfl hrj2 hun' hstop'
      exact ⟨q, out', by simp only [hb, bind_ok]; exact hq⟩

/-- The escaped read, from `start` past clean octets `s` up to a stop, reads the rest of a string
whose characters the grammar decodes, and answers `Ok`. -/
theorem str_escaped_ok {p : Parser} {start : Std.Usize} {s cs r d : Text}
    (fits : Fits p.src) (hv : utf8.Valid p.src.val) (hp : p.Plain)
    (hst : (⟨start.val⟩ : String.Pos.Raw).IsValid (utf8.str hv)) (hspan : Span p.src start s p.pos)
    (hrest : scan.rest p.src p.pos = cs ++ 0x22#u8 :: r) (hu : Unescapes cs d)
    (hstop : Stopped (fun b => ¬ Stops b = true) (cs ++ 0x22#u8 :: r)) :
    ∃ val q, Parser.escaped_string p start = ok (.Ok val, q) ∧
      q = { p with pos := q.pos, store := q.store } := by
  obtain ⟨⟨scratch, pools, hstore⟩, hc, ht, hk⟩ := hp
  have hi : p.pos.val ≤ p.src.val.length := by
    have := congrArg List.length hrest; simp [scan.rest] at this; omega
  unfold Parser.escaped_string
  simp only [hstore, take_default, bind_ok, uncurry_apply_pair, alloc.string.String.clear]
  have hle : start.val ≤ p.pos.val := by have := hspan.2; omega
  have hpos := valid_at hv hi (by
    intro x hx
    rw [hrest] at hx
    exact stops_ascii (by have := hstop x hx; simpa using this))
  obtain ⟨t, htk, -, htu⟩ := slice_valid (p := { p with store := .Text "" pools }) hv hle hi hst hpos
  obtain ⟨u, hu', -⟩ := push_str_valid "" htu
  rw [htk, bind_ok, hu', bind_ok]
  obtain ⟨q1, out3, hl⟩ := str_loop_ok fits hv _ { p with store := .Text "" pools } u cs r d rfl rfl
    hrest hu hstop
  have hq1 := (unescape_sound fits hv _ { p with store := .Text "" pools } u q1 out3 rfl rfl hi hl).1
  have hl' : Parser.unescape { p with store := .Text "" pools } u = ok (.Ok (), q1, out3) := hl
  rw [hl', bind_ok]
  simp only [uncurry_apply_pair]
  simp only [alloc.string.String.len, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, bind_ok]
  split
  · simp only [alloc.string.String.shrink_to_fit, bind_ok]
    exact ⟨_, _, rfl, by rw [hq1]⟩
  · rename_i hsmall
    have hlen : (utf8 out3).length ≤ Usize.max := by
      have e1 : read.SCRATCH_HANDOFF.val = 4096 := by unfold read.SCRATCH_HANDOFF; rfl
      have hi4 : (Slice.from (List.take Usize.max (utf8 out3)) (by simp)).len.val < 4096 := by
        have : ¬ (read.SCRATCH_HANDOFF.val ≤ (Slice.from (List.take Usize.max (utf8 out3))
          (by simp)).len.val) := hsmall
        omega
      have : 4096 ≤ Usize.max := by
        rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
      have hiv : (Slice.from (List.take Usize.max (utf8 out3)) (by simp)).len.val =
          (List.take Usize.max (utf8 out3)).length := by simp [Slice.len]
      rw [hiv, List.length_take] at hi4
      omega
    obtain ⟨t', ht', ht'v⟩ := len_of_utf8 out3 hlen
    simp only [alloc.string.String.as_str, ht', bind_ok,
      Str.Insts.AllocBorrowToOwnedString.to_owned, stringOf_of_utf8 out3 ht'v]
    rw [hq1]
    simp only [Parser.keep_scratch]
    simp only [alloc.string.String.capacity, alloc.string.String.len,
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, utf8_empty, bind_ok]
    simp only [massert, List.take_nil]
    rw [ite_eq_left (by rfl), bind_ok]
    simp only [bind_ok]
    exact ⟨out3, { p with pos := q1.pos, store := .Text out3 pools }, rfl, rfl⟩

/-- A string's characters never start with a quotation mark. -/
theorem str_head_ne {b : Std.U8} {t d : Text} (h : Unescapes (b :: t) d) : b ≠ 0x22#u8 := by
  generalize hx : b :: t = x at h
  cases h with
  | nil => cases hx
  | plain _ h2 _ _ =>
    simp only [List.cons.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    intro hb; subst hb; exact h2 rfl
  | escape _ _ =>
    simp only [List.cons.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    intro hb; exact absurd hb (by decide)

/-- `text_string`, at a string whose characters the grammar decodes, answers `Ok`, and touches
only the parser's position and store. -/
theorem str_text_ok {p : Parser} {cs r d : Text} (fits : Fits p.src) (hv : utf8.Valid p.src.val)
    (hp : p.Plain) (h : scan.rest p.src p.pos = 0x22#u8 :: (cs ++ 0x22#u8 :: r))
    (hu : Unescapes cs d) :
    ∃ cow q, Parser.text_string p = ok (.Ok cow, q) ∧
      q = { p with pos := q.pos, store := q.store } := by
  obtain ⟨start, hst, hs1, hr1⟩ := advance_one fits h
  have hst' : start.val = p.pos.val + 1 := by simpa using hs1.2
  have hi : start.val ≤ p.src.val.length := by have := lt_of_rest h; omega
  obtain ⟨s0, t', d', rfl, hclean, hun', hstop'⟩ := str_split hu r
  obtain ⟨j, hj, hsj, hrj⟩ := escape_at_complete fits hi (by rw [hr1]; simp) hclean hstop'
  unfold Parser.text_string
  rw [hst, bind_ok]
  unfold Parser.skip_to_escape
  simp only [as_bytes_bind, hj, bind_ok, byte_eq]
  cases t' with
  | nil =>
    simp only [List.nil_append] at hrj
    rw [hrj]
    simp only [List.head?_cons]
    obtain ⟨t, ht, -, -⟩ := slice_quoted (p := { p with pos := j }) hv h hst' hrj (by
      have := hsj.2; omega)
    obtain ⟨k, hk, -, -⟩ := advance_one fits hrj
    split
    · simp only [ht, hk, bind_ok]
      exact ⟨_, _, rfl, by rfl⟩
    · next h1 => exact absurd rfl h1
  | cons b t'' =>
    have hb := str_head_ne hun'
    have hstv := valid_past hv hs1 (by simp) (by simp)
    obtain ⟨val, q, he, hq⟩ := str_escaped_ok (p := { p with pos := j }) fits hv hp hstv hsj hrj
      hun' hstop'
    rw [hrj]
    simp only [List.head?_cons, List.cons_append]
    split
    · exact absurd rfl hb
    · rw [he, bind_ok]
      simp only [uncurry_apply_pair, branch_ok, bind_ok]
      exact ⟨_, _, rfl, hq⟩

theorem text_string_complete {p : Parser} {cs r : Text} {s : String} (fits : Fits p.src)
    (hv : utf8.Valid p.src.val) (hp : p.Plain)
    (h : scan.rest p.src p.pos = 0x22#u8 :: (cs ++ 0x22#u8 :: r)) (hc : Chars cs)
    (hu : Unescapes cs (utf8 s)) :
    ∃ cow q, Parser.text_string p = ok (.Ok cow, q) ∧ q = { p with pos := q.pos, store := q.store } ∧
      q.Plain ∧ q.poolsOf = p.poolsOf ∧ Span p.src p.pos (0x22#u8 :: (cs ++ [0x22#u8])) q.pos ∧
      cowText cow = utf8 s ∧
      alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString cow = ok s := by
  obtain ⟨cow, q, htxt, hqeq⟩ := str_text_ok fits hv hp h hu
  obtain ⟨-, hqp, cs', d, hsp, hd, hcow, hvalid, hpools⟩ := text_string_sound fits hv hp h htxt
  have hcs : cs' = cs := by
    have h1 := hsp.1
    rw [h] at h1
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc,
      ] at h1
    exact ((chars_eq hc hd.chars h1).1).symm
  subst hcs
  have hds : d = utf8 s := Unescapes.unique hd hu
  subst hds
  refine ⟨cow, q, htxt, hqeq, hqp, hpools, hsp, hcow, ?_⟩
  cases cow with
  | Borrowed t =>
    obtain ⟨u, hu1, hu2⟩ := utf8.stringOf_valid (hvalid t rfl)
    simp only [alloc.borrow.Cow.into_owned,
      Str.Insts.AllocBorrowToOwnedString.to_owned, hu1]
    rw [utf8_inj (hu2.trans hcow)]
  | Owned s' =>
    simp only [alloc.borrow.Cow.into_owned]
    rw [utf8_inj hcow]

/-- For an object key: the read's `Cow`, as a `str`, is the key's UTF-8, and owned, the key. -/
theorem str_key_complete {p : Parser} {cs r : Text} {s : String} (fits : Fits p.src)
    (hv : utf8.Valid p.src.val) (hp : p.Plain)
    (h : scan.rest p.src p.pos = 0x22#u8 :: (cs ++ 0x22#u8 :: r)) (hc : Chars cs)
    (hu : Unescapes cs (utf8 s)) (hl : (utf8 s).length ≤ Usize.max) :
    ∃ cow q t, Parser.text_string p = ok (.Ok cow, q) ∧
      q = { p with pos := q.pos, store := q.store } ∧
      q.Plain ∧ q.poolsOf = p.poolsOf ∧ Span p.src p.pos (0x22#u8 :: (cs ++ [0x22#u8])) q.pos ∧
      cowText cow = utf8 s ∧
      alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString cow = ok t ∧
      t.val = utf8 s ∧
      alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString cow = ok s := by
  obtain ⟨cow, q, h1, h2, h3, h4, h5, h6, h7⟩ := text_string_complete fits hv hp h hc hu
  obtain ⟨t, ht, htv⟩ := key_deref h6 hl
  exact ⟨cow, q, t, h1, h2, h3, h4, h5, h6, ht, htv, h7⟩

end json.read
