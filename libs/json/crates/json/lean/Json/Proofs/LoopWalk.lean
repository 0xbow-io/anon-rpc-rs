/-
Walking an array's elements and an object's members, by recursion on the length of their text.
-/
module
public import Json.Proofs.LoopFrames
import all Aeneas.Data.List.List
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

/-- A value of the text is a scalar, or an array or object with its text past the bracket. -/
theorem den_cases {v : Text} {j : JVal} (hv : Den v j) :
    Scalar j ∨ (∃ es t, j = .arr es ∧ v = 0x5B#u8 :: t ∧ ArrFwd true t es) ∨
      (∃ ms t, j = .obj ms ∧ v = 0x7B#u8 :: t ∧ ObjFwd true t ms) := by
  cases j with
  | arr es => obtain ⟨t, rfl, h⟩ := arr_fwd hv; exact .inr (.inl ⟨es, t, rfl, rfl, h⟩)
  | obj ms => obtain ⟨t, rfl, h⟩ := obj_fwd hv; exact .inr (.inr ⟨ms, t, rfl, rfl, h⟩)
  | _ => exact .inl trivial

theorem arrFwd_ne {f t es} (h : ArrFwd f t es) : 0 < t.length := by
  cases h with
  | close => simp
  | item _ hv _ => have := List.length_pos_iff.mpr hv.ne_nil; simp; omega

theorem objFwd_ne {f t ms} (h : ObjFwd f t ms) : 0 < t.length := by
  cases h with
  | close => simp
  | item => simp

section
variable (p0 : Parser) (V0 : List value.Value) (E0 : List Entry) (floats : Slice (Std.Usize × F64))
  (base : Std.U16) (skip : read.SkipKey)

/-- An array frame takes one element whose text is shorter than `n`. -/
def ArrStep (n : Nat) : Prop :=
  ∀ {p : Parser} {fr : Frames} {f : Bool} {st : Std.Usize} {L : Lay} {rest : List FL}
    {sep v R : Text} {j : JVal},
    (sep ++ v).length < n →
    LoopInv TopOK p0 V0 E0 p fr ((.Array f st, L) :: rest) →
    base.val + (rest.length + 1) + p.remaining_depth.val = 128 →
    scan.rest p.src p.pos = sep ++ (v ++ R) → KeySep f sep → Den v j → Follow R →
    Within (p.remaining_depth.val - 1) j → Decodable j →
    ∃ q fr' st' L', runL base skip floats p fr = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr' ((.Array false st', L') :: rest) ∧
      scan.rest p.src q.pos = R ∧ q.remaining_depth = p.remaining_depth ∧
      L'.pre = L.pre ∧ L'.text = L.text ++ (sep ++ v) ∧ Span p.src p.pos (sep ++ v) q.pos

/-- An object frame takes one member whose text is shorter than `n`. -/
def ObjStep (n : Nat) : Prop :=
  ∀ {p : Parser} {fr : Frames} {f sk : Bool} {slot st : Std.Usize}
    {large : Option (map.Map String value.Value)} {pre T : Text} {ms : List (Text × JVal)}
    {C : List Entry} {rest : List FL} {sep cs u w v R : Text} {s : String} {j : JVal},
    ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v))).length < n →
    LoopInv TopOK p0 V0 E0 p fr ((.Object f false sk none slot st large, .obj pre T ms C) :: rest) →
    base.val + (rest.length + 1) + p.remaining_depth.val = 128 →
    scan.rest p.src p.pos = (sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ (v ++ R))) →
    KeySep f sep → Chars cs → Unescapes cs (utf8 s) → Ws u → Ws w → Den v j → Follow R →
    Within (p.remaining_depth.val - 1) j → Decodable j → Fresh s ms →
    ∃ q fr' sk' slot' st' large' C', runL base skip floats p fr = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr'
        ((.Object false false sk' none slot' st' large',
          .obj pre (T ++ ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v)))) (ms ++ [(cs, j)]) C') ::
          rest) ∧
      scan.rest p.src q.pos = R ∧ q.remaining_depth = p.remaining_depth ∧
      Span p.src p.pos ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v))) q.pos

end

theorem rest_of_span {src : Slice Std.U8} {i j : Std.Usize} {t R : Text} (hs : Span src i t j)
    (h : scan.rest src i = t ++ R) : scan.rest src j = R := by
  have := hs.1; rw [h] at this; exact (List.append_cancel_left this).symm

/-- Walking an array's elements, up to the space before its `]`. -/
theorem walk_arr {p0 : Parser} {V0 E0} {floats : Slice (Std.Usize × F64)} {base : Std.U16}
    {skip : read.SkipKey} {n : Nat}
    (ih : ∀ m < n, ArrStep p0 V0 E0 floats base skip m ∧ ObjStep p0 V0 E0 floats base skip m) :
    ∀ {f t es}, ArrFwd f t es → ∀ {p : Parser} {fr : Frames} {st : Std.Usize} {L : Lay}
      {rest : List FL} {R : Text},
    t.length < n →
    LoopInv TopOK p0 V0 E0 p fr ((.Array f st, L) :: rest) →
    base.val + (rest.length + 1) + p.remaining_depth.val = 128 →
    scan.rest p.src p.pos = t ++ R →
    WithinAll (p.remaining_depth.val - 1) es → (∀ j ∈ es, Decodable j) →
    ∃ q fr' f' st' L' X w, runL base skip floats p fr = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr' ((.Array f' st', L') :: rest) ∧
      scan.rest p.src q.pos = w ++ 0x5D#u8 :: R ∧ Ws w ∧ Span p.src p.pos X q.pos ∧
      t = X ++ (w ++ [0x5D#u8]) ∧ q.remaining_depth = p.remaining_depth ∧ L'.pre = L.pre := by
  intro f t es hfwd
  induction hfwd with
  | @close first w hw =>
    intro p fr st L rest R _ hI _ h _ _
    exact ⟨p, fr, first, st, L, [], w, rfl, hI, by rw [h]; simp, hw, Span.nil, by simp, rfl, rfl⟩
  | @item first sep v j t js hsep hv ht iht =>
    intro p fr st L rest R hn hI hlv h hW hd
    cases hW with
    | cons hWj hWs =>
      have ht0 := arrFwd_ne ht
      have hlen : (sep ++ v).length + 1 < n := by
        simp only [List.length_append] at hn ⊢; omega
      obtain ⟨q1, fr1, st1, L1, hrun1, hI1, hr1, hrd1, hpre1, -, hsp1⟩ :=
        (ih _ hlen).1 (Nat.lt_succ_self _) hI hlv (R := t ++ R) (by rw [h]; simp) hsep hv
          (arrFwd_follow ht) hWj (hd _ List.mem_cons_self)
      have hq1src : q1.src = p.src := hI1.2.1.trans hI.2.1.symm
      obtain ⟨q2, fr2, f2, st2, L2, X, w, hrun2, hI2, hr2, hw, hsp2, ht2, hrd2, hpre2⟩ :=
        iht (by simp only [List.length_append] at hn; omega) hI1 (by rw [hrd1]; exact hlv)
          (by rw [hq1src]; exact hr1) (by rw [hrd1]; exact hWs)
          (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      refine ⟨q2, fr2, f2, st2, L2, (sep ++ v) ++ X, w, hrun1.trans hrun2, hI2, ?_, hw,
        hsp1.trans (hq1src ▸ hsp2), by rw [ht2]; simp, by rw [hrd2, hrd1], by rw [hpre2, hpre1]⟩
      rw [← hq1src]; exact hr2

theorem fresh_of_apart {ms ns : List (Text × JVal)} {cs : Text} {j : JVal} {s : String}
    (hp : (ms ++ (cs, j) :: ns).Pairwise Apart) (hu : Unescapes cs (utf8 s)) : Fresh s ms := by
  intro m hm hmu
  rw [List.pairwise_append] at hp
  exact hp.2.2 m hm (cs, j) List.mem_cons_self (utf8 s) hmu hu

/-- Walking an object's members, up to the space before its `}`. -/
theorem walk_obj {p0 : Parser} {V0 E0} {floats : Slice (Std.Usize × F64)} {base : Std.U16}
    {skip : read.SkipKey} {n : Nat}
    (ih : ∀ m < n, ArrStep p0 V0 E0 floats base skip m ∧ ObjStep p0 V0 E0 floats base skip m) :
    ∀ {f t ns}, ObjFwd f t ns → ∀ {p : Parser} {fr : Frames} {sk : Bool} {slot st : Std.Usize}
      {large : Option (map.Map String value.Value)} {pre T : Text} {ms : List (Text × JVal)}
      {C : List Entry} {rest : List FL} {R : Text},
    t.length < n →
    LoopInv TopOK p0 V0 E0 p fr ((.Object f false sk none slot st large, .obj pre T ms C) :: rest) →
    base.val + (rest.length + 1) + p.remaining_depth.val = 128 →
    scan.rest p.src p.pos = t ++ R →
    (ms ++ ns).Pairwise Apart → (∀ m ∈ ns, ∃ s, Unescapes m.1 (utf8 s)) → (∀ m ∈ ns, Decodable m.2) →
    WithinAll (p.remaining_depth.val - 1) (ns.map Prod.snd) →
    ∃ q fr' f' sk' slot' st' large' L' X w, runL base skip floats p fr = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr' ((.Object f' false sk' none slot' st' large', L') :: rest) ∧
      scan.rest p.src q.pos = w ++ 0x7D#u8 :: R ∧ Ws w ∧ Span p.src p.pos X q.pos ∧
      t = X ++ (w ++ [0x7D#u8]) ∧ q.remaining_depth = p.remaining_depth ∧ L'.pre = pre := by
  intro f t ns hfwd
  induction hfwd with
  | @close first w hw =>
    intro p fr sk slot st large pre T ms C rest R _ hI _ h _ _ _ _
    exact ⟨p, fr, first, sk, slot, st, large, _, [], w, rfl, hI, by rw [h]; simp, hw, Span.nil,
      by simp, rfl, rfl⟩
  | @item first sep cs u w v j t ms' hsep hc hu hw hv ht iht =>
    intro p fr sk slot st large pre T ms C rest R hn hI hlv h hpw hnames hdec hW
    simp only [List.map_cons] at hW
    cases hW with
    | cons hWj hWs =>
      have ht0 := objFwd_ne ht
      obtain ⟨s, hus⟩ := hnames _ List.mem_cons_self
      have hlen : ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v))).length + 1 < n := by
        simp only [List.length_append, List.length_cons] at hn ⊢; omega
      obtain ⟨q1, fr1, sk1, slot1, st1, large1, C1, hrun1, hI1, hr1, hrd1, hsp1⟩ :=
        (ih _ hlen).2 (Nat.lt_succ_self _) hI hlv (R := t ++ R) (by rw [h]; simp) hsep hc hus hu hw hv
          (objFwd_follow ht) hWj (hdec _ List.mem_cons_self) (fresh_of_apart hpw hus)
      have hq1src : q1.src = p.src := hI1.2.1.trans hI.2.1.symm
      obtain ⟨q2, fr2, f2, sk2, slot2, st2, large2, L2, X, w2, hrun2, hI2, hr2, hw2, hsp2, ht2, hrd2,
          hpre2⟩ :=
        iht (by simp only [List.length_append, List.length_cons] at hn; omega) hI1
          (by rw [hrd1]; exact hlv) (by rw [hq1src]; exact hr1) (by simpa using hpw)
          (fun m hm => hnames m (List.mem_cons_of_mem _ hm))
          (fun m hm => hdec m (List.mem_cons_of_mem _ hm)) (by rw [hrd1]; exact hWs)
      refine ⟨q2, fr2, f2, sk2, slot2, st2, large2, L2,
        ((sep ++ quoted cs) ++ ((u ++ [0x3A#u8]) ++ (w ++ v))) ++ X, w2, hrun1.trans hrun2, hI2, ?_, hw2,
        hsp1.trans (hq1src ▸ hsp2), by rw [ht2]; simp, by rw [hrd2, hrd1], hpre2⟩
      rw [← hq1src]; exact hr2

theorem within_arr {k : Nat} {es : List JVal} (h : Within k (.arr es)) : ∃ m, k = m + 1 ∧ WithinAll m es := by
  cases h; exact ⟨_, rfl, ‹_›⟩

theorem within_obj {k : Nat} {ms : List (Text × JVal)} (h : Within k (.obj ms)) :
    ∃ m, k = m + 1 ∧ WithinAll m (ms.map Prod.snd) := by
  cases h; exact ⟨_, rfl, ‹_›⟩

theorem opener_arr {top : FL → Prop} {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {f : Bool}
    {st : Std.Usize} {L : Lay} {rest : List FL}
    (hI : LoopInv top p0 V0 E0 p fr ((.Array f st, L) :: rest)) : L.opener = 0x5B#u8 := by
  obtain ⟨-, -, ⟨sc, P, -, hpile⟩, -⟩ := hI
  obtain ⟨V', E', -, hc, -⟩ := hpile
  cases L with
  | arr => rfl
  | obj => exact absurd hc id

/-- A fresh object frame has read nothing. -/
theorem new_obj {p0 : Parser} {V0 E0} {p : Parser} {fr : Frames} {st : Std.Usize} {L : Lay}
    {rest : List FL}
    (hI : LoopInv TopOK p0 V0 E0 p fr ((.Object true false false none 0#usize st none, L) :: rest)) :
    ∃ pre C, L = .obj pre [] [] C := by
  have hI0 := hI
  obtain ⟨-, -, ⟨sc, P, -, hpile⟩, -, -, ⟨fl, rest', hls, htop⟩, -⟩ := hI0
  cases hls
  obtain ⟨V', E', -, hc, -⟩ := hpile
  cases L with
  | arr => exact absurd hc id
  | obj pre T ms C =>
    obtain ⟨-, hacc⟩ := htop
    simp only [MemAcc, ite_true] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact ⟨pre, C, rfl⟩

theorem decodable_arr {es : List JVal} (h : Decodable (.arr es)) : ∀ j ∈ es, Decodable j := by
  cases h; assumption

theorem decodable_obj {ms : List (Text × JVal)} (h : Decodable (.obj ms)) :
    (∀ m ∈ ms, ∃ s, Unescapes m.1 (utf8 s)) ∧ ms.Pairwise Apart ∧ ∀ m ∈ ms, Decodable m.2 := by
  cases h with
  | obj h1 h2 h3 => exact ⟨h1, not_repeats_iff.mp h2, h3⟩

/-- A container just opened: its members, then its close. -/
theorem nested {p0 : Parser} {V0 E0} {floats : Slice (Std.Usize × F64)} (hfl : floats.val = [])
    {base : Std.U16} {skip : read.SkipKey} {n : Nat}
    (ih : ∀ m < n, ArrStep p0 V0 E0 floats base skip m ∧ ObjStep p0 V0 E0 floats base skip m)
    (hroom : V0.length + E0.length + p0.src.val.length + 1 ≤ Usize.max)
    {q1 : Parser} {fr1 : Frames} {nf F1 : value.decode.Building} {nfL L1 : Lay} {rest : List FL}
    (hI1 : LoopInv TopOK p0 V0 E0 q1 fr1 ((nf, nfL) :: (F1, L1) :: rest))
    (hlv : base.val + (rest.length + 2) + q1.remaining_depth.val = 128)
    (hfresh : ∀ k, keyOf F1 = some k → Fresh k L1.ms)
    {P : value.decode.Pools} {b : Std.U8} {t R : Text} {j : JVal} (hop : Opened P b nf)
    (hj : (b = 0x5B#u8 ∧ ∃ es, j = .arr es ∧ ArrFwd true t es) ∨
      (b = 0x7B#u8 ∧ ∃ ms, j = .obj ms ∧ ObjFwd true t ms))
    (hW : Within q1.remaining_depth.val j) (hd : Decodable j) (ht : t.length < n)
    (h : scan.rest q1.src q1.pos = t ++ R) :
    ∃ q fr' F' L', runL base skip floats q1 fr1 = runL base skip floats q fr' ∧
      LoopInv TopOK p0 V0 E0 q fr' ((F', L') :: rest) ∧ L'.opener = L1.opener ∧ firstOf F' = false ∧
      Span q1.src q1.pos t q.pos ∧ q.remaining_depth.val = q1.remaining_depth.val + 1 := by
  have key : ∀ {q2 : Parser} {fr2 : Frames} {G : value.decode.Building} {L2 : Lay} {X w : Text},
      runL base skip floats q1 fr1 = runL base skip floats q2 fr2 →
      LoopInv TopOK p0 V0 E0 q2 fr2 ((G, L2) :: (F1, L1) :: rest) →
      scan.rest q2.src q2.pos = w ++ closerOf G :: R → Ws w → Span q1.src q1.pos X q2.pos →
      t = X ++ (w ++ [closerOf G]) → q2.remaining_depth = q1.remaining_depth →
      ∃ q fr' F' L', runL base skip floats q1 fr1 = runL base skip floats q fr' ∧
        LoopInv TopOK p0 V0 E0 q fr' ((F', L') :: rest) ∧ L'.opener = L1.opener ∧ firstOf F' = false ∧
        Span q1.src q1.pos t q.pos ∧ q.remaining_depth.val = q1.remaining_depth.val + 1 := by
    intro q2 fr2 G L2 X w hrun2 hI2 hr2 hw hsp2 ht2 hrd2
    have hq2src : q2.src = q1.src := hI2.2.1.trans hI1.2.1.symm
    obtain ⟨q3, fr3, ls3, hrun3, hI3, hN, hl3, hsp3, hrd3⟩ :=
      step_close_inner hfl hI2 (by rw [hrd2]; exact hlv) hroom hfresh hr2 hw
    obtain ⟨F', L', rfl, ho, hf⟩ := next_cls hN hl3
    refine ⟨q3, fr3, F', L', hrun2.trans hrun3, hI3, ho, hf, ?_, by rw [hrd3, hrd2]⟩
    rw [ht2]; exact hsp2.trans (hq2src ▸ hsp3)
  rcases hj with ⟨rfl, es, rfl, hfwd⟩ | ⟨rfl, ms, rfl, hfwd⟩
  · rcases hop with ⟨-, rfl⟩ | ⟨hb, -⟩
    swap; · exact absurd hb (by decide)
    obtain ⟨m, hm, hWs⟩ := within_arr hW
    obtain ⟨q2, fr2, f2, st2, L2, X, w, hrun2, hI2, hr2, hw, hsp2, ht2, hrd2, -⟩ :=
      walk_arr ih hfwd ht hI1 (by simpa [Nat.add_assoc] using hlv) h (by rw [hm]; simpa using hWs)
        (decodable_arr hd)
    exact key hrun2 hI2 (by rw [hI2.2.1, ← hI1.2.1]; exact hr2) hw hsp2 ht2 hrd2
  · rcases hop with ⟨hb, -⟩ | ⟨-, rfl⟩
    · exact absurd hb (by decide)
    obtain ⟨pre, C, rfl⟩ := new_obj hI1
    obtain ⟨m, hm, hWs⟩ := within_obj hW
    obtain ⟨hn, hpw, hdm⟩ := decodable_obj hd
    obtain ⟨q2, fr2, f2, sk2, slot2, st2, large2, L2, X, w, hrun2, hI2, hr2, hw, hsp2, ht2, hrd2, -⟩ :=
      walk_obj ih hfwd ht hI1 (by simpa [Nat.add_assoc] using hlv) h (by simpa using hpw) hn hdm
        (by rw [hm]; simpa using hWs)
    exact key hrun2 hI2 (by rw [hI2.2.1, ← hI1.2.1]; exact hr2) hw hsp2 ht2 hrd2

end json.read
