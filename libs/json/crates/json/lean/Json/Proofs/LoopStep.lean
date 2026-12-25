/-
One pass of the build loop at the invariant: a scalar element or member, the open of a container,
and the close of an inner or the outermost container.
-/
module
public import Json.Proofs.LoopPass
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- No name among `ms` stands for the octets of `k`. -/
def Fresh (k : String) (ms : List (Text × JVal)) : Prop := ∀ m ∈ ms, ¬ Unescapes m.1 (utf8 k)

theorem members_mem_es : ∀ {ms : List (Text × JVal)} {es : List (String × value.Value)},
    DenotesMembers ms es → ∀ e ∈ es, ∃ m ∈ ms, Unescapes m.1 (utf8 e.1)
  | _, _, .nil => fun _ he => absurd he List.not_mem_nil
  | _, _, .cons hk _ hm => fun e he => (List.mem_cons.mp he).elim
      (fun h => ⟨_, List.mem_cons_self, h ▸ hk⟩)
      (fun he => let ⟨m, hm', h⟩ := members_mem_es hm e he; ⟨m, List.mem_cons_of_mem _ hm', h⟩)

theorem absent_of_fresh {ms ms' : List (Text × JVal)} {C : List Entry} {k : String}
    (hp : ms'.Perm ms) (hd : DenotesMembers ms' C) (hf : Fresh k ms) : Absent (utf8 k) C := by
  intro e he heq
  obtain ⟨m, hm, hu⟩ := members_mem_es hd e he
  rw [heq] at hu
  exact hf m (hp.mem_iff.mp hm) hu

/-- `rest`'s parser: the same, at another position past the text it read. -/
theorem ready_at {p : Parser} {t : Text} {j : Std.Usize} (hr : Ready p) (hs : Span p.src p.pos t j) :
    Ready { p with pos := j } :=
  ready_of hr rfl hr.2.2.2 hs

/-- A scalar element of an array: one pass takes it. -/
theorem step_scalar_arr {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {f : Bool} {st : Std.Usize}
    {L : Lay} {rest : List FL} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {base : Std.U16} {skip : read.SkipKey}
    (hI : LoopInv TopOK p0 V0 E0 p fr ((.Array f st, L) :: rest))
    (hlv : base.val + (rest.length + 1) + p.remaining_depth.val = 128)
    (hroom : V0.length + E0.length + p0.src.val.length + 1 ≤ Usize.max)
    {sep v R : Text} {j : JVal} (h : scan.rest p.src p.pos = sep ++ (v ++ R)) (hsep : KeySep f sep)
    (hv : Den v j) (hR : Follow R) (hs : Scalar j) (hd : Decodable j) :
    ∃ q fr' ls', runL base skip floats p fr = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr' ls' ∧ Next p.src p.pos ((.Array f st, L) :: rest) ls' ∧
      ls'.length = rest.length + 1 ∧ Span p.src p.pos (sep ++ v) q.pos ∧
      q.remaining_depth = p.remaining_depth := by
  have hI0 := hI
  obtain ⟨hr, hsrc, -, hinv, hl, -⟩ := hI0
  obtain ⟨sc, P, hst, hcap⟩ := loop_cap hI
  have hdepth := loop_depth hI
  obtain ⟨j1, back, hbody, hsp1, hr1, hback⟩ :=
    fb_body_arr_more (base := base) (skip := skip) (floats := floats) hr.1 hinv hl (fb_depth_pos hI) h hsep hv
  obtain ⟨hinvb, hlb, hdb⟩ := hback (.Array false st)
  have hlast : (stack.toList (back (some (.Array false st)))).getLast? = some (.Array false st) := by
    rw [hlb]; simp
  have hq : Ready { p with pos := j1 } := ready_at hr hsp1
  obtain ⟨q2, fr2, hblk, hsp2, hrd2, hdep2, -⟩ := fb_start_scalar (q := { p with pos := j1 })
    (back := back) (F := .Array false st) (before := p.pos) (base := base) hfl hq
    (w := []) (v := v) (R := R) (by simpa using hr1) ws_nil' hv hR hs hd hinvb hlast hst
    (show P.values.val.length + 1 ≤ Usize.max by omega) (by have := hsp1.2; simp only; omega)
    (by rw [hdb, hdepth]; simpa using hlv)
  have hb : bodyL base skip floats p fr = ok (contOf q2 fr2 floats) := by
    rw [hbody]; exact hblk
  obtain ⟨hrun, -, ls', hI', hN⟩ := pass hfl hI hb
  refine ⟨q2, fr2, ls', hrun, hI', hN, ?_, by simpa using hsp1.trans hsp2, hrd2⟩
  rw [← loop_depth hI', hdep2, hdb, hdepth]; simp

theorem rest_len_le {src : Slice Std.U8} {i : Std.Usize} {a b : Text} (h : scan.rest src i = a ++ b) :
    a.length ≤ src.val.length := by
  have := congrArg List.length h
  simp only [rest, List.length_drop, List.length_append] at this
  omega

/-- What an object frame on top of the pile keeps of its entries. -/
theorem obj_top {top : FL → Prop} {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames}
    {f sk : Bool} {key : Option String} {slot st : Std.Usize} {large : Option (map.Map String value.Value)}
    {pre T : Text} {ms : List (Text × JVal)} {C : List Entry} {rest : List FL}
    (hI : LoopInv top p0 V0 E0 p fr ((.Object f false sk key slot st large, .obj pre T ms C) :: rest))
    {k : String} (hf : Fresh k ms) :
    ∃ sc P, p.store = .Text sc P ∧
      (large = none → st.val ≤ P.entries.val.length ∧ Sorted (P.entries.val.drop st.val) ∧
        Fit (P.entries.val.drop st.val) ∧ Absent (utf8 k) (P.entries.val.drop st.val)) ∧
      (∀ m, large = some m → Absent (utf8 k) (mapEntries m) ∧ Fit (mapEntries m)) ∧
      (large = none → P.entries.val.drop st.val = C) ∧ st.val ≤ P.entries.val.length := by
  obtain ⟨-, -, ⟨sc, P, hst, hpile⟩, -⟩ := hI
  obtain ⟨V', E', -, hc, -, hE, -⟩ := hpile
  obtain ⟨-, hstart, -, hs, hfit, ⟨ms', hp, hdm⟩, hlarge⟩ := hc
  have hab := absent_of_fresh hp hdm hf
  refine ⟨sc, P, hst, fun hn => ?_, fun m hm => ?_, fun hn => ?_, by rw [hE, hstart]; simp⟩
  · subst hn
    have : P.entries.val.drop st.val = C := by rw [hE, hstart]; simp [ents]
    rw [this]; exact ⟨by rw [hE, hstart]; simp, hs, hfit, hab⟩
  · rw [hlarge m hm]; exact ⟨hab, hfit⟩
  · subst hn; rw [hE, hstart]; simp [ents]

/-- A scalar member of an object: one pass takes its name and its value. -/
theorem step_scalar_obj {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {f sk : Bool}
    {slot st : Std.Usize} {large : Option (map.Map String value.Value)} {pre T : Text}
    {ms : List (Text × JVal)} {C : List Entry}
    {rest : List FL} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {base : Std.U16} {skip : read.SkipKey}
    (hI : LoopInv TopOK p0 V0 E0 p fr ((.Object f false sk none slot st large, .obj pre T ms C) :: rest))
    (hlv : base.val + (rest.length + 1) + p.remaining_depth.val = 128)
    (hroom : V0.length + E0.length + p0.src.val.length + 1 ≤ Usize.max)
    {sep cs u w v R : Text} {s : String} {j : JVal}
    (h : scan.rest p.src p.pos = (sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ (v ++ R))))
    (hsep : KeySep f sep) (hc : Chars cs) (hu : Unescapes cs (utf8 s)) (hwu : Ws u) (hw : Ws w)
    (hv : Den v j) (hR : Follow R) (hs : Scalar j) (hd : Decodable j) (hfr : Fresh s ms) :
    ∃ q fr' ls', runL base skip floats p fr = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr' ls' ∧
      Next p.src p.pos ((.Object f false sk none slot st large, .obj pre T ms C) :: rest) ls' ∧
      ls'.length = rest.length + 1 ∧
      Span p.src p.pos ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v))) q.pos ∧
      q.remaining_depth = p.remaining_depth := by
  have hI0 := hI
  obtain ⟨hr, hsrc, -, hinv, hl, -⟩ := hI0
  obtain ⟨sc0, P0, hst0, hcap⟩ := loop_cap hI
  obtain ⟨sc, P, hst, hn, hm, -, hle⟩ := obj_top hI hfr
  rw [hst0] at hst
  cases hst
  have hdepth := loop_depth hI
  have hlen : (utf8 s).length ≤ Usize.max := by
    have h1 := hu.length_le
    have h2 := rest_len_le (a := sep ++ (0x22#u8 :: cs)) (b := 0x22#u8 :: ((u ++ [0x3A#u8]) ++ (w ++ (v ++ R))))
      (src := p.src) (i := p.pos) (by rw [h]; simp)
    have h3 := hr.1
    unfold Fits at h3
    simp only [List.length_append, List.length_cons] at h2
    omega
  obtain ⟨q1, place, back, hbody, hq1, hpl1, hpo1, hsp1, hr1, hplace, hback⟩ :=
    fb_body_obj_more (base := base) (skip := skip) (floats := floats) hr.1 hr.2.1 hr.2.2.2 hinv hl
      (fb_depth_pos hI) h hsep hc hu hwu hlen hst0 hn hm
  have hq1src : q1.src = p.src := by rw [hq1]
  have hq1rd : q1.remaining_depth = p.remaining_depth := by rw [hq1]
  have hpo1' : q1.poolsOf = some P0 := by rw [hpo1]; simp [Parser.poolsOf, hst0]
  obtain ⟨sc1, hst1⟩ := store_of_pools hpo1'
  set F1 : value.decode.Building := .Object false false sk (some s) place st large with hF1
  obtain ⟨hinvb, hlb, hdb⟩ := hback F1
  have hlast : (stack.toList (back (some F1))).getLast? = some F1 := by rw [hlb]; simp
  have hq : Ready q1 := ready_of hr hq1src hpl1 hsp1
  have hatt : AttachOK P0 F1 := by
    refine ⟨s, rfl, hlen, hle, by omega, fun hn' => ?_, hm⟩
    · obtain ⟨-, h2, h3, h4⟩ := hn hn'
      exact ⟨h2, h3, h4, hplace hn'⟩
  obtain ⟨q2, fr2, hblk, hsp2, hrd2, hdep2, -⟩ := fb_start_scalar (q := q1)
    (back := back) (F := F1) (before := p.pos) (base := base) hfl hq
    (w := w) (v := v) (R := R) (by rw [hq1src, hr1]) hw hv hR hs hd hinvb hlast hst1 hatt
    (by have := hsp1.2; omega)
    (by rw [hdb, hdepth, hq1rd]; simpa using hlv)
  have hb : bodyL base skip floats p fr = ok (contOf q2 fr2 floats) := by
    rw [hbody]; exact hblk
  obtain ⟨hrun, -, ls', hI', hN⟩ := pass hfl hI hb
  refine ⟨q2, fr2, ls', hrun, hI', hN, ?_, ?_, by rw [hrd2, hq1rd]⟩
  · rw [← loop_depth hI', hdep2, hdb, hdepth]; simp
  · have := hsp1.trans (hq1src ▸ hsp2)
    simpa using this

/-- The frame a container's bracket opens, as the loop pushes it. -/
def Opened (P : value.decode.Pools) (b : Std.U8) (nf : value.decode.Building) : Prop :=
  (b = 0x5B#u8 ∧ nf = .Array true (alloc.vec.Vec.len P.values)) ∨
  (b = 0x7B#u8 ∧ nf = .Object true false false none 0#usize (alloc.vec.Vec.len P.entries) none)

/-- After a push: the frames' new top is the frame pushed, and the one below it the frame written
back. -/
theorem opened_frames {top : FL → Prop} {p0 : Parser} {V0 E0} {q : Parser} {fr : Frames}
    {ls : List FL} {X : List value.decode.Building} {F1 nf : value.decode.Building}
    (hI : LoopInv top p0 V0 E0 q fr ls) (hl : stack.toList fr = X ++ [F1] ++ [nf])
    {g fl : FL} {rest : List FL} (hls : ls = g :: fl :: rest) : g.1 = nf ∧ fl.1 = F1 := by
  obtain ⟨-, -, -, -, hl', -⟩ := hI
  rw [hl, hls] at hl'
  simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at hl'
  have := congrArg List.reverse hl'
  simp at this
  exact ⟨this.1.symm, this.2.1.symm⟩

/-- A container element of an array: the pass reads its bracket and opens its frame. -/
theorem step_open_arr {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {f : Bool} {st : Std.Usize}
    {L : Lay} {rest : List FL} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {base : Std.U16} {skip : read.SkipKey}
    (hI : LoopInv TopOK p0 V0 E0 p fr ((.Array f st, L) :: rest))
    (hlv : base.val + (rest.length + 1) + p.remaining_depth.val = 128)
    (hdepth : 2 ≤ p.remaining_depth.val)
    {sep x R : Text} {b : Std.U8} (h : scan.rest p.src p.pos = sep ++ (b :: x ++ R)) (hsep : KeySep f sep)
    (hb : b = 0x5B#u8 ∨ b = 0x7B#u8) :
    ∃ q fr' nf nfL fl', runL base skip floats p fr = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr' ((nf, nfL) :: fl' :: rest) ∧
      (∃ sc P, p.store = .Text sc P ∧ Opened P b nf) ∧ fl'.1 = .Array false st ∧
      fl'.2.opener = L.opener ∧ fl'.2.ms = L.ms ∧
      Span p.src p.pos (sep ++ [b]) q.pos ∧ q.remaining_depth.val + 1 = p.remaining_depth.val := by
  have hI0 := hI
  obtain ⟨hr, hsrc, ⟨sc, P, hst, -⟩, hinv, hl, -⟩ := hI0
  have hdepth' := loop_depth hI
  have hhead : ¬ isWs b ∧ b ≠ 0x5D#u8 := by rcases hb with rfl | rfl <;> decide
  -- The separator, as `fb_next_element` reads it.
  have hne : ∃ j1, Parser.text_next_element p f = ok (.Ok true, { p with pos := j1 }, false) ∧
      Span p.src p.pos sep j1 ∧ scan.rest p.src j1 = b :: (x ++ R) := by
    rcases hsep with ⟨rfl, hs⟩ | ⟨rfl, w0, u0, rfl, hw0, hu0⟩
    · exact next_element_first hr.1 (by rw [h]; simp) hs hhead.1 hhead.2
    · exact next_element_more hr.1 (by rw [h]; simp) hw0 hu0 hhead.1 hhead.2
  obtain ⟨j1, hne, hsp1, hr1⟩ := hne
  obtain ⟨back, hbody, hback⟩ :=
    fb_body_arr_of (base := base) (skip := skip) (floats := floats) hinv hl (fb_depth_pos hI) hne
  obtain ⟨hinvb, hlb, hdb⟩ := hback (.Array false st)
  have hq : Ready { p with pos := j1 } := ready_at hr hsp1
  obtain ⟨q2, fr2, nf, hblk, hsp2, hrd2, -, -, hl2, hdep2, hcase⟩ := fb_start_open
    (q := { p with pos := j1 }) (back := back) (F := .Array false st) (before := p.pos) (base := base)
    hfl hq (w := []) (R := x ++ R) (by simpa using hr1) ws_nil' hb hdepth hinvb hst
    (by have := hsp1.2; simp only; omega) (by rw [hdb, hdepth']; simpa using hlv)
  have hb : bodyL base skip floats p fr = ok (contOf q2 fr2 floats) := by
    rw [hbody]; exact hblk
  obtain ⟨hrun, -, ls', hI', hN⟩ := pass hfl hI hb
  have hlen : ls'.length = rest.length + 2 := by
    rw [← loop_depth hI', hdep2, hdb, hdepth']; simp
  cases hN with
  | put => simp at hlen
  | cls => simp at hlen
  | @opn fl fl' nf' rest' h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨hnf, hfl'⟩ := opened_frames (X := (rest.map Prod.fst).reverse) (F1 := .Array false st)
      (nf := nf) hI' (by rw [hl2, hlb]; simp) rfl
    obtain ⟨nfB, nfL⟩ := nf'
    simp only at hnf
    subst hnf
    refine ⟨q2, fr2, nfB, nfL, fl', hrun, hI', ⟨sc, P, hst, ?_⟩, hfl', h1, h2, ?_, by simpa using hrd2⟩
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
    · simpa using hsp1.trans hsp2

/-- A container member of an object: the pass reads its name, colon and bracket and opens its
frame. -/
theorem step_open_obj {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {f sk : Bool}
    {slot st : Std.Usize} {large : Option (map.Map String value.Value)} {pre T : Text}
    {ms : List (Text × JVal)} {C : List Entry}
    {rest : List FL} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {base : Std.U16} {skip : read.SkipKey}
    (hI : LoopInv TopOK p0 V0 E0 p fr ((.Object f false sk none slot st large, .obj pre T ms C) :: rest))
    (hlv : base.val + (rest.length + 1) + p.remaining_depth.val = 128)
    (hdepth : 2 ≤ p.remaining_depth.val)
    {sep cs u w x R : Text} {s : String} {b : Std.U8}
    (h : scan.rest p.src p.pos = (sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ (b :: x ++ R))))
    (hsep : KeySep f sep) (hc : Chars cs) (hu : Unescapes cs (utf8 s)) (hwu : Ws u) (hw : Ws w)
    (hb : b = 0x5B#u8 ∨ b = 0x7B#u8) (hfr : Fresh s ms) :
    ∃ q fr' nf nfL fl' place, runL base skip floats p fr = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr' ((nf, nfL) :: fl' :: rest) ∧
      (∃ sc P, p.store = .Text sc P ∧ Opened P b nf) ∧
      fl'.1 = .Object false false sk (some s) place st large ∧
      fl'.2.opener = 0x7B#u8 ∧ fl'.2.ms = ms ∧
      Span p.src p.pos ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ [b]))) q.pos ∧
      q.remaining_depth.val + 1 = p.remaining_depth.val := by
  have hI0 := hI
  obtain ⟨hr, hsrc, -, hinv, hl, -⟩ := hI0
  obtain ⟨sc, P, hst, hn, hm, -, hle⟩ := obj_top hI hfr
  have hdepth' := loop_depth hI
  have hlen : (utf8 s).length ≤ Usize.max := by
    have h1 := hu.length_le
    have h2 := rest_len_le (a := sep ++ (0x22#u8 :: cs)) (b := 0x22#u8 :: ((u ++ [0x3A#u8]) ++ (w ++ (b :: x ++ R))))
      (src := p.src) (i := p.pos) (by rw [h]; simp)
    have h3 := hr.1
    unfold Fits at h3
    simp only [List.length_append, List.length_cons] at h2
    omega
  obtain ⟨q1, place, back, hbody, hq1, hpl1, hpo1, hsp1, hr1, hplace, hback⟩ :=
    fb_body_obj_more (base := base) (skip := skip) (floats := floats) hr.1 hr.2.1 hr.2.2.2 hinv hl
      (fb_depth_pos hI) h hsep hc hu hwu hlen hst hn hm
  have hq1src : q1.src = p.src := by rw [hq1]
  have hq1rd : q1.remaining_depth = p.remaining_depth := by rw [hq1]
  have hpo1' : q1.poolsOf = some P := by rw [hpo1]; simp [Parser.poolsOf, hst]
  obtain ⟨sc1, hst1⟩ := store_of_pools hpo1'
  set F1 : value.decode.Building := .Object false false sk (some s) place st large with hF1
  obtain ⟨hinvb, hlb, hdb⟩ := hback F1
  have hq : Ready q1 := ready_of hr hq1src hpl1 hsp1
  obtain ⟨q2, fr2, nf, hblk, hsp2, hrd2, -, -, hl2, hdep2, hcase⟩ := fb_start_open
    (q := q1) (back := back) (F := F1) (before := p.pos) (base := base)
    hfl hq (w := w) (R := x ++ R) (by rw [hq1src, hr1]; simp) hw hb (by rw [hq1rd]; exact hdepth)
    hinvb hst1 (by have := hsp1.2; omega) (by rw [hdb, hdepth', hq1rd]; simpa using hlv)
  have hb' : bodyL base skip floats p fr = ok (contOf q2 fr2 floats) := by
    rw [hbody]; exact hblk
  obtain ⟨hrun, -, ls', hI', hN⟩ := pass hfl hI hb'
  have hlen' : ls'.length = rest.length + 2 := by
    rw [← loop_depth hI', hdep2, hdb, hdepth']; simp
  cases hN with
  | put => simp at hlen'
  | cls => simp at hlen'
  | @opn fl fl' nf' rest' h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨hnf, hfl'⟩ := opened_frames (X := (rest.map Prod.fst).reverse) (F1 := F1)
      (nf := nf) hI' (by rw [hl2, hlb]; simp) rfl
    obtain ⟨nfB, nfL⟩ := nf'
    simp only at hnf
    subst hnf
    refine ⟨q2, fr2, nfB, nfL, fl', place, hrun, hI', ⟨sc, P, hst, ?_⟩, hfl', h1, h2, ?_,
      by rw [← hq1rd]; simpa using hrd2⟩
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by rw [h2]⟩
      · exact .inr ⟨h1, by rw [h2]⟩
    · have := hsp1.trans (hq1src ▸ hsp2)
      simpa using this

/-- The frame below the innermost, waiting for the value it builds, can take it. -/
theorem attachOK_waits {V0 E0} {F1 : value.decode.Building} {L1 : Lay} {rest : List FL}
    {V' : List value.Value} {E' : List Entry} (hpile : Pile V0 E0 ((F1, L1) :: rest) V' E')
    (hwt : Waits (F1, L1)) (hfresh : ∀ k, keyOf F1 = some k → Fresh k L1.ms)
    (hcap : V'.length + E'.length + 1 ≤ Usize.max) {P2 : value.decode.Pools}
    (hv : P2.values.val = V') (he : P2.entries.val = E') : AttachOK P2 F1 := by
  obtain ⟨V2, E2, -, hc, -, hE, -⟩ := hpile
  cases F1 with
  | Array f st => simp only [AttachOK]; rw [hv]; omega
  | Object f skips sk key slot st large =>
    cases L1 with
    | arr => exact absurd hc id
    | obj pre T ms C =>
      obtain ⟨-, hstart, -, hs, hfit, ⟨ms', hp, hdm⟩, hlarge⟩ := hc
      obtain ⟨-, k, cs, rfl, hk, hkl, hsmall, -⟩ := hwt
      have hab := absent_of_fresh hp hdm (hfresh k rfl)
      refine ⟨k, rfl, hkl, by rw [he, hE, hstart]; simp, by rw [he]; omega, fun hn => ?_, fun m hm => ?_⟩
      · subst hn
        have hd : P2.entries.val.drop st.val = C := by rw [he, hE, hstart]; simp [ents]
        rw [hd]
        exact ⟨hs, hfit, hab, (hsmall rfl).2⟩
      · rw [hlarge m hm]; exact ⟨hab, hfit⟩

/-- A pass at the innermost frame's close, as a close block. -/
theorem step_close_body {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {G : value.decode.Building}
    {L : Lay} {rest : List FL} {floats : Slice (Std.Usize × F64)} {base : Std.U16} {skip : read.SkipKey}
    (hI : LoopInv TopOK p0 V0 E0 p fr ((G, L) :: rest)) {w R : Text}
    (h : scan.rest p.src p.pos = w ++ closerOf G :: R) (hw : Ws w) :
    ∃ j1 back, bodyL base skip floats p fr = closeE base p.pos floats { p with pos := j1 } back G ∧
      Span p.src p.pos w j1 ∧ scan.rest p.src j1 = closerOf G :: R ∧ ∀ y, stack.Inv (back (some y)) ∧
        stack.toList (back (some y)) = (((y, L) :: rest).map Prod.fst).reverse ∧
        (back (some y)).depth = fr.depth := by
  have hI0 := hI
  obtain ⟨hr, -, ⟨sc, P, -, hpile⟩, hinv, hl, ⟨fl, rest', hls, htop⟩, -⟩ := hI0
  cases hls
  obtain ⟨V', E', -, hc, -⟩ := hpile
  cases G with
  | Array f st => exact fb_body_arr_close hr.1 hinv hl (fb_depth_pos hI) h hw
  | Object f skips sk key slot st large =>
    cases L with
    | arr => exact absurd hc id
    | obj pre T ms C =>
      have hsk : skips = false := hc.2.2.1
      have hk : key = none := htop.1
      subst hsk hk
      exact fb_body_obj_close hr.1 hinv hl (fb_depth_pos hI) h hw

/-- Closing an inner container: its value goes to the frame below. -/
theorem step_close_inner {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {G F1 : value.decode.Building}
    {L L1 : Lay} {rest : List FL} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {base : Std.U16} {skip : read.SkipKey}
    (hI : LoopInv TopOK p0 V0 E0 p fr ((G, L) :: (F1, L1) :: rest))
    (hlv : base.val + (rest.length + 2) + p.remaining_depth.val = 128)
    (hroom : V0.length + E0.length + p0.src.val.length + 1 ≤ Usize.max)
    (hfresh : ∀ k, keyOf F1 = some k → Fresh k L1.ms)
    {w R : Text} (h : scan.rest p.src p.pos = w ++ closerOf G :: R) (hw : Ws w) :
    ∃ q fr' ls', runL base skip floats p fr = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr' ls' ∧ Next p.src p.pos ((G, L) :: (F1, L1) :: rest) ls' ∧
      ls'.length = rest.length + 1 ∧ Span p.src p.pos (w ++ [closerOf G]) q.pos ∧
      q.remaining_depth.val = p.remaining_depth.val + 1 := by
  have hI0 := hI
  obtain ⟨hr, -, ⟨sc, P, hst, hpile⟩, -, -, -⟩ := hI0
  obtain ⟨V', E', hrest, hc, hV, hE, hhead⟩ := hpile
  obtain ⟨sc0, P0, hst0, hcap⟩ := loop_cap hI
  rw [hst] at hst0; cases hst0
  have hdepth := loop_depth hI
  obtain ⟨j1, back, hb, hsp1, hr1, hback⟩ := step_close_body (base := base) (skip := skip)
    (floats := floats) hI h hw
  obtain ⟨hinvb, hlb, hdb⟩ := hback G
  obtain ⟨q2, val1, frames2, P2, hhd, hq2, hP2v, hP2e, hsp2, hrd2, hinv2, hl2, hdep2⟩ :=
    fb_close_head (q := { p with pos := j1 }) (back := back) (G := G) (L := L) (base := base)
      (before := p.pos) (floats := floats) (X := (((F1, L1) :: rest).map Prod.fst).reverse) (w := [])
      (R := R) hr.1 (by simpa using hr1) ws_nil' (by simp only; omega) hinvb
      (by rw [hlb]; simp) hst hc hV hE
  have hhd' : closeE base p.pos floats { p with pos := j1 } back G = tailE base p.pos floats q2 frames2 val1 :=
    hhd
  have hdep2' : frames2.depth.val = rest.length + 1 := by rw [hdep2, hdb, hdepth]; simp
  have h0 : frames2.depth ≠ 0#u16 := by
    intro e; rw [e] at hdep2'; simp at hdep2'
  have hlast : (stack.toList frames2).getLast? = some F1 := by rw [hl2]; simp
  have hst2 : q2.store = .Text sc P2 := by rw [hq2]
  have hcap' : V'.length + E'.length + 1 ≤ Usize.max := by
    rw [hV, hE] at hcap; simp only [List.length_append] at hcap; omega
  have hatt := attachOK_waits hrest (hhead _ rfl) hfresh hcap' hP2v hP2e
  have hq2pos : p.pos.val < q2.pos.val := by
    have := hsp1.2; have := hsp2.2; simp only [List.length_append, List.length_singleton] at *; omega
  obtain ⟨P3, fr3, htl, -, hdep3⟩ := fb_tail_inner (base := base) (floats := floats) (val1 := val1) h0
    hinv2 hlast hst2 hatt hq2pos (by rw [hdep2', hq2, hrd2]; simp only at hlv ⊢; omega)
  have hbd : bodyL base skip floats p fr = ok (contOf { q2 with store := .Text sc P3 } fr3 floats) := by
    rw [hb, hhd', htl]
  obtain ⟨hrun, -, ls', hI', hN⟩ := pass hfl hI hbd
  refine ⟨_, fr3, ls', hrun, hI', hN, ?_, ?_, ?_⟩
  · rw [← loop_depth hI', hdep3, hdep2']
  · have := hsp1.trans hsp2; simpa using this
  · show q2.remaining_depth.val = _
    rw [hrd2]

/-- Closing the outermost container: the loop answers its value. -/
theorem step_close_outer {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {G : value.decode.Building}
    {L : Lay} {floats : Slice (Std.Usize × F64)} {base : Std.U16} {skip : read.SkipKey}
    (hI : LoopInv TopOK p0 V0 E0 p fr [(G, L)])
    (hlv : base.val + 1 + p.remaining_depth.val = 128)
    {w R : Text} (h : scan.rest p.src p.pos = w ++ closerOf G :: R) (hw : Ws w) :
    ∃ x q f fl, runL base skip floats p fr = ok (.Ok x, q, f, fl) ∧
      Span p.src p.pos (w ++ [closerOf G]) q.pos := by
  have hI0 := hI
  obtain ⟨hr, -, ⟨sc, P, hst, hpile⟩, -, -, -⟩ := hI0
  obtain ⟨V', E', hrest, hc, hV, hE, hhead⟩ := hpile
  have hdepth := loop_depth hI
  obtain ⟨j1, back, hb, hsp1, hr1, hback⟩ := step_close_body (base := base) (skip := skip)
    (floats := floats) hI h hw
  obtain ⟨hinvb, hlb, hdb⟩ := hback G
  obtain ⟨q2, val1, frames2, P2, hhd, hq2, -, -, hsp2, hrd2, hinv2, hl2, hdep2⟩ :=
    fb_close_head (q := { p with pos := j1 }) (back := back) (G := G) (L := L) (base := base)
      (before := p.pos) (floats := floats) (X := []) (w := [])
      (R := R) hr.1 (by simpa using hr1) ws_nil' (by simp only; omega) hinvb
      (by rw [hlb]; simp) hst hc hV hE
  have hhd' : closeE base p.pos floats { p with pos := j1 } back G = tailE base p.pos floats q2 frames2 val1 :=
    hhd
  have h0 : frames2.depth = 0#u16 := by
    apply UScalar.eq_of_val_eq; rw [hdep2, hdb, hdepth]; simp
  have htl := fb_tail_outer (base := base) (before := p.pos) (floats := floats) (val1 := val1) h0
    (q := q2) (by rw [hrd2]; simp only; omega)
  refine ⟨val1, q2, frames2, floats, ?_, by have := hsp1.trans hsp2; simpa using this⟩
  unfold runL value.decode.build_loop
  rw [loop_unfold]
  have hbd : bodyL base skip floats p fr = ok (done (.Ok val1, q2, frames2, floats)) := by
    rw [hb, hhd', htl]
  simp only [bodyL] at hbd
  simp only [hbd, bind_ok]

end json.read
