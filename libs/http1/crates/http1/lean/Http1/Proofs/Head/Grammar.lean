/-
Which octet strings the reader takes: `readHead` and `parseHead` against the grammar of
`Spec/Head.lean`. These are statements about the specification alone; `parse_head_spec` carries
them to the crate.
-/
import Http1.Proofs.Head.Lines
open Http1.Head

namespace http1.HeadProof

/-! ## The reader on a head of the grammar -/

theorem eol_bytes (e : Http1.Head.Error) (l : Eol) (t : List Nat) :
    eol e (l.bytes ++ t) = .ok ((), t) := by
  cases l <;> simp [Eol.bytes, eol, expect]

theorem eol_bytes_ne (l : Eol) : ∃ b r, l.bytes = b :: r ∧ (b = 13 ∨ b = 10) := by
  cases l
  · exact ⟨13, [10], rfl, Or.inl rfl⟩
  · exact ⟨10, [], rfl, Or.inr rfl⟩

theorem skipEmpty_bytes (es : List Eol) (b : Nat) (r : List Nat) (hb : b ≠ 13 ∧ b ≠ 10) :
    skipEmpty ((es.map Eol.bytes).flatten ++ b :: r) = .ok (b :: r) := by
  induction es with
  | nil => simp [skipEmpty_cons, hb.1, hb.2]
  | cons e es ih =>
    cases e <;> simp [Eol.bytes, skipEmpty_cons, ih]

theorem version_bytes (m : Nat) (hm : m ∈ minors) (t : List Nat) :
    version (httpVersion m ++ t) = .ok (m, t) := by
  simp only [minors, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp [version, httpVersion]

theorem codeValue_three (a b c : Nat) :
    codeValue [a, b, c] = 100 * (a - 48) + 10 * (b - 48) + (c - 48) := by
  simp [codeValue]; ring

theorem statusCode_bytes (code : List Nat) (h3 : code.length = 3) (hd : ∀ b ∈ code, isDigit b)
    (t : List Nat) : statusCode (code ++ t) = .ok (codeValue code, t) := by
  match code, h3 with
  | [a, b, c], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
    simp [statusCode, digit, hd.1, hd.2.1, hd.2.2, codeValue_three]

theorem reason_bytes (r : List Nat) (hr : ∀ b ∈ r, isValueByte b) (l : Eol) (t : List Nat) :
    reason (r ++ l.bytes ++ t) = .ok ((), t) := by
  induction r with
  | nil => cases l <;> simp [Eol.bytes, reason, expect]
  | cons b r ih =>
    have hb := hr b (by simp)
    have hbn : b ≠ 13 ∧ b ≠ 10 := by
      constructor <;> intro e <;> subst e <;> simp [isValueByte, isWs, isFieldVchar, isVchar,
        isObsText] at hb
    simp only [List.cons_append, reason, hbn.1, hbn.2, hb, ite_false, ite_true]
    exact ih (fun x hx => hr x (by simp [hx]))

theorem statusEnd_bytes (r : Option (List Nat)) (hr : ∀ rr, r = some rr → ∀ b ∈ rr, isValueByte b)
    (l : Eol) (t : List Nat) : statusEnd (reasonBytes r ++ l.bytes ++ t) = .ok ((), t) := by
  cases r with
  | none => cases l <;> simp [reasonBytes, Eol.bytes, statusEnd, expect]
  | some rr =>
    simp only [reasonBytes, List.cons_append, statusEnd, ite_true]
    exact reason_bytes rr (hr rr rfl) l t

theorem fieldVchar_value {b : Nat} (h : isFieldVchar b = true) : isValueByte b = true := by
  simp [isValueByte, h]

theorem fieldVchar_not_ws {b : Nat} (h : isFieldVchar b = true) : isWs b = false := by
  simp only [isFieldVchar, isVchar, isObsText, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [isWs, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

theorem eol_not_value (l : Eol) (t : List Nat) :
    ∃ c s, l.bytes ++ t = c :: s ∧ isValueByte c = false ∧ isWs c = false ∧ (c = 13 ∨ c = 10) := by
  cases l
  · exact ⟨13, 10 :: t, rfl, by decide, by decide, Or.inl rfl⟩
  · exact ⟨10, t, rfl, by decide, by decide, Or.inr rfl⟩

theorem trimEnd_append_ws (v a : List Nat) (ha : ∀ x ∈ a, isWs x = true)
    (hv : ∀ b, v.getLast? = some b → isWs b = false) : trimEnd (v ++ a) = v := by
  unfold trimEnd
  rw [List.reverse_append, List.dropWhile_append_of_pos (by simpa using ha)]
  cases hr : v.reverse with
  | nil => simp at hr; simp [hr]
  | cons y ys =>
    have : v.getLast? = some y := by
      rw [← List.head?_reverse, hr]; rfl
    rw [List.dropWhile_cons_of_neg (by simp [hv y this]), ← hr, List.reverse_reverse]

theorem fieldLine_bytes (F : FieldLine) (hF : F.Grammar) (t : List Nat) :
    fieldLine (F.bytes ++ t) = .ok ((F.name, F.value), t) := by
  obtain ⟨hn0, hn, hb, ⟨hv1, hv2, hv3⟩, ha⟩ := hF
  have hnt : ∀ x ∈ F.name, isTchar x = true := hn
  have h58 : isTchar 58 = false := by decide
  have hd : (F.bytes ++ t).dropWhile isTchar =
      58 :: (F.before ++ F.value ++ F.after ++ F.eol.bytes ++ t) := by
    simp only [FieldLine.bytes, List.append_assoc, List.cons_append]
    rw [List.dropWhile_append_of_pos hnt, List.dropWhile_cons_of_neg (by simp [h58])]
  have htk : (F.bytes ++ t).takeWhile isTchar = F.name := by
    simp only [FieldLine.bytes, List.append_assoc, List.cons_append]
    rw [List.takeWhile_append_of_pos hnt, List.takeWhile_cons_of_neg (by simp [h58])]
    simp
  obtain ⟨c, s, hcs, hcv, hcw, hc⟩ := eol_not_value F.eol t
  unfold fieldLine
  rw [hd]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hbw : ∀ x ∈ F.before, isWs x = true := hb
  have haw : ∀ x ∈ F.after, isWs x = true := ha
  simp only [List.append_assoc]
  rw [List.dropWhile_append_of_pos hbw]
  cases hval : F.value with
  | nil =>
    rw [List.nil_append, List.dropWhile_append_of_pos haw, hcs,
      List.dropWhile_cons_of_neg (by simp [hcw])]
    simp only [hcv, Bool.false_eq_true, ↓reduceIte, hc, if_true]
    rw [← hcs, eol_bytes, htk]
  | cons v0 vs =>
    have hv0 : isFieldVchar v0 = true := hv2 v0 (by simp [hval])
    rw [List.cons_append, List.dropWhile_cons_of_neg (by simp [fieldVchar_not_ws hv0])]
    simp only [fieldVchar_value hv0, ↓reduceIte]
    have hall : ∀ x ∈ F.value ++ F.after, isValueByte x = true := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hv1 x hx
      · simp [isValueByte, haw x hx]
    rw [hval] at hall
    have e1 : v0 :: (vs ++ (F.after ++ (F.eol.bytes ++ t))) =
        (v0 :: vs ++ F.after) ++ (c :: s) := by
      rw [← hcs]; simp
    rw [e1, List.dropWhile_append_of_pos hall, List.takeWhile_append_of_pos hall,
      List.dropWhile_cons_of_neg (by simp [hcv]), List.takeWhile_cons_of_neg (by simp [hcv]),
      ← hcs, eol_bytes, htk, List.append_nil]
    rw [trimEnd_append_ws _ _ haw]
    intro b hb'
    rw [← hval] at hb'
    exact fieldVchar_not_ws (hv3 b hb')

theorem tchar_not_eol {b : Nat} (h : isTchar b = true) : b ≠ 13 ∧ b ≠ 10 := by
  constructor <;> intro e <;> subst e <;> revert h <;> decide

theorem fieldLine_bytes_length (F : FieldLine) : 2 ≤ F.bytes.length := by
  obtain ⟨b, r, hb, -⟩ := eol_bytes_ne F.eol
  simp [FieldLine.bytes, hb]; omega

theorem fieldLinesFuel_bytes (FL : List FieldLine) (hFL : ∀ F ∈ FL, F.Grammar) (last : Eol)
    (t : List Nat) : ∀ (acc : List (List Nat × List Nat)) (n : Nat),
    ((FL.map FieldLine.bytes).flatten ++ last.bytes ++ t).length ≤ n →
    acc.length + FL.length ≤ headersMax →
    fieldLinesFuel n acc ((FL.map FieldLine.bytes).flatten ++ last.bytes ++ t) =
      .ok (acc ++ FL.map (fun F => (F.name, F.value)), t) := by
  induction FL with
  | nil =>
    intro acc n hn _
    obtain ⟨b, r, hb, hb'⟩ := eol_bytes_ne last
    cases n with
    | zero => simp [hb] at hn
    | succ n => cases last <;> simp [Eol.bytes, fieldLinesFuel, expect]
  | cons F FL ih =>
    intro acc n hn hc
    obtain ⟨hn0, hnt, -⟩ := hFL F (by simp)
    obtain ⟨b, nr, hnm⟩ := List.exists_cons_of_ne_nil hn0
    have hbt : isTchar b = true := hnt b (by simp [hnm])
    have hbe := tchar_not_eol hbt
    have hFb : F.bytes = b :: (nr ++ 58 :: (F.before ++ F.value ++ F.after ++ F.eol.bytes)) := by
      simp [FieldLine.bytes, hnm]
    have hl := fieldLine_bytes_length F
    set R := (FL.map FieldLine.bytes).flatten ++ last.bytes ++ t with hR
    have e1 : (List.map FieldLine.bytes (F :: FL)).flatten ++ last.bytes ++ t = F.bytes ++ R := by
      simp [hR]
    rw [e1] at hn ⊢
    cases n with
    | zero => simp only [List.length_append] at hn; omega
    | succ n =>
      have e2 : F.bytes ++ R =
          b :: (nr ++ 58 :: (F.before ++ F.value ++ F.after ++ F.eol.bytes) ++ R) := by
        rw [hFb]; simp
      rw [e2]
      simp only [fieldLinesFuel, hbe.1, hbe.2, hbt, ↓reduceIte]
      rw [← e2, fieldLine_bytes F (hFL F (by simp)) R]
      have hc' : ¬ acc.length = headersMax := by simp at hc; omega
      simp only [hc', ↓reduceIte]
      rw [ih (fun G hG => hFL G (by simp [hG])) (acc ++ [(F.name, F.value)]) n
        (by simp at hn; omega) (by simp at hc ⊢; omega)]
      simp

theorem readHead_bytes (H : Head) (hG : H.Grammar) (hs : statusMin ≤ H.status)
    (hf : H.fields.length ≤ headersMax) (t : List Nat) :
    readHead (H.bytes ++ t) = .ok H.parsed := by
  obtain ⟨hm, h3, hd, hr, hF⟩ := hG
  set R := (H.fields.map FieldLine.bytes).flatten ++ H.last.bytes ++ t with hR
  have e1 : H.bytes ++ t = (H.empty.map Eol.bytes).flatten ++ 72 ::
      ((84 :: 84 :: 80 :: 47 :: 49 :: 46 :: [48 + H.minor]) ++ 32 :: H.code ++
        reasonBytes H.reason ++ H.statusEol.bytes ++ R) := by
    simp [Head.bytes, httpVersion, hR]
  unfold readHead statusLine
  rw [e1, skipEmpty_bytes _ _ _ (by omega)]
  simp only
  have e2 : 72 :: ((84 :: 84 :: 80 :: 47 :: 49 :: 46 :: [48 + H.minor]) ++ 32 :: H.code ++
      reasonBytes H.reason ++ H.statusEol.bytes ++ R) =
      httpVersion H.minor ++
        (32 :: (H.code ++ (reasonBytes H.reason ++ H.statusEol.bytes ++ R))) := by
    simp [httpVersion]
  rw [e2, version_bytes _ hm]
  simp only [expect, ↓reduceIte]
  rw [statusCode_bytes _ h3 hd]
  simp only
  rw [statusEnd_bytes _ hr]
  simp only [fieldLines]
  rw [hR, fieldLinesFuel_bytes _ hF _ _ [] _ (le_refl _) (by simpa using hf)]
  have hs' : ¬ codeValue H.code < statusMin := by simp [Head.status] at hs; omega
  simp only [hs', ↓reduceIte, List.nil_append, List.map_map]
  congr 1
  simp only [Head.parsed, Parsed.mk.injEq, true_and]
  refine ⟨rfl, rfl, ?_⟩
  simp [Head.bytes]
  omega

/-! ## A head the reader takes is one of the grammar -/

theorem expect_ok {w : Nat} {e : Http1.Head.Error} {l t : List Nat} {u : Unit}
    (h : expect w e l = .ok (u, t)) : l = w :: t := by
  cases l with
  | nil => simp [expect] at h
  | cons b r =>
    simp only [expect] at h
    split at h
    · simp at h; subst_vars; rfl
    · simp at h

theorem eol_ok {e : Http1.Head.Error} {l t : List Nat} {u : Unit} (h : eol e l = .ok (u, t)) :
    ∃ el : Eol, l = el.bytes ++ t := by
  cases l with
  | nil => simp [eol] at h
  | cons b r =>
    simp only [eol] at h
    split at h
    · rename_i hb; subst hb; have := expect_ok h; subst this; exact ⟨.crlf, rfl⟩
    · split at h
      · rename_i hb; subst hb; simp at h; subst h; exact ⟨.lf, rfl⟩
      · simp at h

theorem skipEmpty_ok (n : Nat) : ∀ bs r, bs.length ≤ n → skipEmpty bs = .ok r →
    ∃ es : List Eol, bs = (es.map Eol.bytes).flatten ++ r := by
  induction n with
  | zero =>
    intro bs r hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [skipEmpty] at h
  | succ n ih =>
    intro bs r hn h
    cases bs with
    | nil => simp [skipEmpty] at h
    | cons b t =>
      rw [skipEmpty_cons] at h
      split at h
      · rename_i hb
        cases t with
        | nil => simp at h
        | cons c t =>
          simp only at h
          split at h
          · rename_i hc
            obtain ⟨es, hes⟩ := ih t r (by simp at hn; omega) h
            exact ⟨.crlf :: es, by simp [hb, hc, hes, Eol.bytes]⟩
          · simp at h
      · split at h
        · rename_i _ hb
          obtain ⟨es, hes⟩ := ih t r (by simp at hn; omega) h
          exact ⟨.lf :: es, by simp [hb, hes, Eol.bytes]⟩
        · simp at h; exact ⟨[], by simp [h]⟩

theorem version_ok {bs r : List Nat} {m : Nat} (h : version bs = .ok (m, r)) :
    m ∈ minors ∧ bs = httpVersion m ++ r := by
  unfold version at h
  split at h
  · split at h
    · rename_i _ h0
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [minors], by rw [← h0, List.take_append_drop]⟩
    · split at h
      · rename_i _ _ h1
        simp at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [minors], by rw [← h1, List.take_append_drop]⟩
      · simp at h
  · split at h <;> simp at h

theorem digit_ok {l r : List Nat} {x : Nat} (h : digit l = .ok (x, r)) :
    ∃ b, l = b :: r ∧ isDigit b ∧ x = b - 48 := by
  cases l with
  | nil => simp [digit] at h
  | cons b t =>
    simp only [digit] at h
    split at h
    · rename_i hb; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨b, rfl, hb, rfl⟩
    · simp at h

theorem statusCode_ok {l r : List Nat} {c : Nat} (h : statusCode l = .ok (c, r)) :
    ∃ code, code.length = 3 ∧ (∀ b ∈ code, isDigit b) ∧ l = code ++ r ∧ codeValue code = c := by
  unfold statusCode at h
  split at h
  · simp at h
  · rename_i a r1 h1
    split at h
    · simp at h
    · rename_i b r2 h2
      split at h
      · simp at h
      · rename_i c' r3 h3
        simp at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨x, rfl, hx, rfl⟩ := digit_ok h1
        obtain ⟨y, rfl, hy, rfl⟩ := digit_ok h2
        obtain ⟨z, rfl, hz, rfl⟩ := digit_ok h3
        refine ⟨[x, y, z], rfl, by simp [hx, hy, hz], rfl, ?_⟩
        rw [codeValue_three]

theorem reason_ok {l t : List Nat} {u : Unit} (h : reason l = .ok (u, t)) :
    ∃ rr el, (∀ b ∈ rr, isValueByte b) ∧ l = rr ++ (Eol.bytes el) ++ t := by
  induction l with
  | nil => simp [reason] at h
  | cons b r ih =>
    simp only [reason] at h
    split at h
    · rename_i hb; subst hb; have := expect_ok h; subst this
      exact ⟨[], .crlf, by simp, rfl⟩
    · split at h
      · rename_i _ hb; subst hb; simp at h; subst h; exact ⟨[], .lf, by simp, rfl⟩
      · split at h
        · rename_i hv
          obtain ⟨rr, el, hrr, he⟩ := ih h
          exact ⟨b :: rr, el, List.forall_mem_cons.mpr ⟨hv, hrr⟩, by simp [he]⟩
        · simp at h

theorem statusEnd_ok {l t : List Nat} {u : Unit} (h : statusEnd l = .ok (u, t)) :
    ∃ ro el, (∀ rr, ro = some rr → ∀ b ∈ rr, isValueByte b) ∧
      l = reasonBytes ro ++ (Eol.bytes el) ++ t := by
  cases l with
  | nil => simp [statusEnd] at h
  | cons b r =>
    simp only [statusEnd] at h
    split at h
    · rename_i hb; subst hb
      obtain ⟨rr, el, hrr, he⟩ := reason_ok h
      exact ⟨some rr, el, by simpa using hrr, by simp [reasonBytes, he]⟩
    · split at h
      · rename_i _ hb; subst hb; have := expect_ok h; subst this
        exact ⟨none, .crlf, by simp, rfl⟩
      · split at h
        · rename_i _ _ hb; subst hb; simp at h; subst h; exact ⟨none, .lf, by simp, rfl⟩
        · simp at h

theorem statusLine_ok {bs r : List Nat} {m c : Nat} (h : statusLine bs = .ok ((m, c), r)) :
    ∃ (es : List Eol) (code : List Nat) (ro : Option (List Nat)) (el : Eol),
      m ∈ minors ∧ code.length = 3 ∧ (∀ b ∈ code, isDigit b) ∧ codeValue code = c ∧
      (∀ rr, ro = some rr → ∀ b ∈ rr, isValueByte b) ∧
      bs = (es.map Eol.bytes).flatten ++ httpVersion m ++ 32 :: code ++ reasonBytes ro ++
        el.bytes ++ r := by
  unfold statusLine at h
  split at h
  · simp at h
  · rename_i r1 h1
    split at h
    · simp at h
    · rename_i m1 r2 h2
      split at h
      · simp at h
      · rename_i r3 h3
        split at h
        · simp at h
        · rename_i c1 r4 h4
          split at h
          · simp at h
          · rename_i r5 h5
            simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨es, hes⟩ := skipEmpty_ok bs.length bs r1 (le_refl _) h1
            obtain ⟨hm, hv⟩ := version_ok h2
            have h3' := expect_ok h3
            obtain ⟨code, hl, hd, hc, hcv⟩ := statusCode_ok h4
            obtain ⟨ro, el, hro, he⟩ := statusEnd_ok h5
            refine ⟨es, code, ro, el, hm, hl, hd, hcv, hro, ?_⟩
            rw [hes, hv, h3', hc, he]
            simp

theorem takeWhile_all (p : Nat → Bool) (l : List Nat) : ∀ x ∈ l.takeWhile p, p x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih x hx
    · rw [List.takeWhile_cons_of_neg ha] at hx; simp at hx

theorem trimEnd_split (V : List Nat) : ∃ A, V = trimEnd V ++ A ∧ (∀ x ∈ A, isWs x = true) ∧
    ∀ b, (trimEnd V).getLast? = some b → isWs b = false := by
  refine ⟨(V.reverse.takeWhile isWs).reverse, ?_, ?_, ?_⟩
  · unfold trimEnd
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro x hx
    simp only [List.mem_reverse] at hx
    exact takeWhile_all _ _ x hx
  · intro b hb
    unfold trimEnd at hb
    rw [List.getLast?_reverse] at hb
    cases hd : V.reverse.dropWhile isWs with
    | nil => simp [hd] at hb
    | cons y ys =>
      rw [hd] at hb; simp at hb; subst hb
      exact head_dropWhile hd

theorem value_not_ws {b : Nat} (hv : isValueByte b = true) (hw : isWs b = false) :
    isFieldVchar b = true := by
  simp only [isValueByte, hw, Bool.false_or] at hv; exact hv

theorem fieldLine_ok {b : Nat} {r t n v : List Nat} (hb : isTchar b = true)
    (h : fieldLine (b :: r) = .ok ((n, v), t)) :
    ∃ F : FieldLine, F.Grammar ∧ b :: r = F.bytes ++ t ∧ F.name = n ∧ F.value = v := by
  unfold fieldLine at h
  set l := b :: r with hl
  have hsplit := List.takeWhile_append_dropWhile (p := isTchar) (l := l)
  have hn0 : l.takeWhile isTchar ≠ [] := by simp [hl, List.takeWhile_cons_of_pos hb]
  split at h
  · simp at h
  · rename_i c0 r1 hd
    split at h
    · simp at h
    · rename_i h58
      have h58' : c0 = 58 := by simpa using h58
      subst h58'
      have hsw := List.takeWhile_append_dropWhile (p := isWs) (l := r1)
      split at h
      · simp at h
      · rename_i c s hcs
        have hcw : isWs c = false := head_dropWhile hcs
        split at h
        · rename_i hcv
          split at h
          · rename_i t1 he
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
            obtain ⟨el, hel⟩ := eol_ok he
            obtain ⟨A, hA, hAw, hlast⟩ := trimEnd_split ((c :: s).takeWhile isValueByte)
            have hvs := List.takeWhile_append_dropWhile (p := isValueByte) (l := c :: s)
            refine ⟨⟨l.takeWhile isTchar, r1.takeWhile isWs,
              trimEnd ((c :: s).takeWhile isValueByte), A, el⟩, ?_, ?_, rfl, rfl⟩
            · refine ⟨hn0, takeWhile_all _ _, takeWhile_all _ _, ⟨?_, ?_, ?_⟩, hAw⟩
              · intro x hx
                apply takeWhile_all isValueByte (c :: s) x
                rw [hA]; exact List.mem_append_left _ hx
              · intro x hx
                have hpre : (c :: s).takeWhile isValueByte = c :: s.takeWhile isValueByte := by
                  rw [List.takeWhile_cons_of_pos hcv]
                rw [hpre] at hx hA
                cases hT : trimEnd (c :: s.takeWhile isValueByte) with
                | nil => rw [hT] at hx; simp at hx
                | cons y ys =>
                  rw [hT] at hA hx; simp at hA hx; rw [← hx, ← hA.1]
                  exact value_not_ws hcv hcw
              · intro x hx
                have hxv : isValueByte x = true := by
                  apply takeWhile_all isValueByte (c :: s) x
                  rw [hA]; exact List.mem_append_left _ (List.mem_of_getLast? hx)
                exact value_not_ws hxv (hlast x hx)
            · have h1 : r1 = r1.takeWhile isWs ++ (c :: s) := by rw [← hcs, hsw]
              have h2 :
                  c :: s = trimEnd ((c :: s).takeWhile isValueByte) ++ A ++ (el.bytes ++ t1) := by
                rw [← hA, ← hel, hvs]
              have h3 : l = l.takeWhile isTchar ++ 58 :: r1 := by rw [← hd, hsplit]
              unfold FieldLine.bytes
              calc l = l.takeWhile isTchar ++ 58 :: r1 := h3
                _ = l.takeWhile isTchar ++ 58 :: (r1.takeWhile isWs ++ (c :: s)) := by
                    conv_lhs => rw [h1]
                _ = _ := by conv_lhs => rw [h2]
                            simp
          · simp at h
        · split at h
          · split at h
            · rename_i t1 he
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
              obtain ⟨el, hel⟩ := eol_ok he
              refine ⟨⟨l.takeWhile isTchar, r1.takeWhile isWs, [], [], el⟩, ?_, ?_, rfl, rfl⟩
              · exact ⟨hn0, takeWhile_all _ _, takeWhile_all _ _, ⟨by simp, by simp, by simp⟩,
                  by simp⟩
              · have h1 : r1 = r1.takeWhile isWs ++ (c :: s) := by rw [← hcs, hsw]
                have h3 : l = l.takeWhile isTchar ++ 58 :: r1 := by rw [← hd, hsplit]
                unfold FieldLine.bytes
                calc l = l.takeWhile isTchar ++ 58 :: r1 := h3
                  _ = l.takeWhile isTchar ++ 58 :: (r1.takeWhile isWs ++ (c :: s)) := by
                      conv_lhs => rw [h1]
                  _ = _ := by conv_lhs => rw [hel]
                              simp
            · simp at h
          · simp at h

theorem fieldLinesFuel_ok (n : Nat) : ∀ (acc fs : List (List Nat × List Nat)) (l t : List Nat),
    acc.length ≤ headersMax → fieldLinesFuel n acc l = .ok (fs, t) →
    ∃ (FL : List FieldLine) (last : Eol), (∀ F ∈ FL, F.Grammar) ∧
      l = (FL.map FieldLine.bytes).flatten ++ last.bytes ++ t ∧
      fs = acc ++ FL.map (fun F => (F.name, F.value)) ∧ acc.length + FL.length ≤ headersMax := by
  induction n with
  | zero => intro acc fs l t _ h; simp [fieldLinesFuel] at h
  | succ n ih =>
    intro acc fs l t hacc h
    cases l with
    | nil => simp [fieldLinesFuel] at h
    | cons b r =>
      simp only [fieldLinesFuel] at h
      split at h
      · rename_i hb
        split at h
        · rename_i t1 he
          simp at h; obtain ⟨rfl, rfl⟩ := h
          have := expect_ok he
          subst hb; subst this
          exact ⟨[], .crlf, by simp, rfl, by simp, by simpa using hacc⟩
        · simp at h
      · split at h
        · rename_i _ hb
          simp at h; obtain ⟨rfl, rfl⟩ := h
          subst hb
          exact ⟨[], .lf, by simp, rfl, by simp, by simpa using hacc⟩
        · split at h
          · rename_i _ _ ht
            split at h
            · rename_i f t1 hf
              split at h
              · simp at h
              · rename_i hlen
                obtain ⟨nm, vl⟩ := f
                obtain ⟨F, hF, hbF, hnF, hvF⟩ := fieldLine_ok ht hf
                obtain ⟨FL, last, hFL, hl, hfs, hc⟩ :=
                  ih (acc ++ [(nm, vl)]) fs t1 t (by simp; omega) h
                refine ⟨F :: FL, last, ?_, ?_, ?_, ?_⟩
                · intro G hG
                  rcases List.mem_cons.mp hG with rfl | hG
                  · exact hF
                  · exact hFL G hG
                · rw [hbF, hl]; simp
                · rw [hfs, ← hnF, ← hvF]; simp
                · simp at hc ⊢; omega
            · simp at h
          · simp at h

theorem readHead_ok {bs : List Nat} {P : Parsed} (h : readHead bs = .ok P) :
    ∃ (H : Head) (t : List Nat), H.Grammar ∧ statusMin ≤ H.status ∧
      H.fields.length ≤ headersMax ∧ bs = H.bytes ++ t ∧ P = H.parsed := by
  unfold readHead at h
  split at h
  · simp at h
  · rename_i m c r hs
    split at h
    · simp at h
    · rename_i fs t hfl
      split at h
      · simp at h
      · rename_i hc
        simp at h; subst h
        obtain ⟨es, code, ro, el, hm, h3, hd, hcv, hro, hbs⟩ := statusLine_ok hs
        obtain ⟨FL, last, hFL, hr, hfs, hlen⟩ :=
          fieldLinesFuel_ok _ [] fs r t (by simp [headersMax]) hfl
        let H : Head := ⟨es, m, code, ro, el, FL, last⟩
        have hbsH : bs = H.bytes ++ t := by
          rw [hbs, hr]; simp [H, Head.bytes]
        refine ⟨H, t, ⟨hm, h3, hd, hro, hFL⟩, ?_, by simpa using hlen, hbsH, ?_⟩
        · simp only [Head.status, H, hcv]; omega
        · simp only [Head.parsed, H, hfs, List.nil_append, List.map_map, Head.status, hcv]
          congr 1
          rw [hbsH]; simp; rfl

/-! ## Exactly the heads of the grammar -/

/-- `readHead` takes exactly a head of the grammar with a status of at least `statusMin` and at
most `headersMax` field lines at the start of the octets, and gives what that head holds. -/
theorem readHead_iff (bs : List Nat) (P : Parsed) :
    readHead bs = .ok P ↔ ∃ H : Head, H.Grammar ∧ statusMin ≤ H.status ∧
      H.fields.length ≤ headersMax ∧ H.bytes <+: bs ∧ H.parsed = P := by
  constructor
  · intro h
    obtain ⟨H, t, hG, hs, hf, hbs, hP⟩ := readHead_ok h
    exact ⟨H, hG, hs, hf, ⟨t, hbs.symm⟩, hP.symm⟩
  · rintro ⟨H, hG, hs, hf, ⟨t, rfl⟩, rfl⟩
    exact readHead_bytes H hG hs hf t

theorem prefix_take_iff' (l bs : List Nat) (n : Nat) :
    l <+: bs.take n ↔ l <+: bs ∧ l.length ≤ n := by
  constructor
  · intro h
    exact ⟨h.trans (List.take_prefix n bs), by have := h.length_le; simp at this; omega⟩
  · rintro ⟨⟨t, rfl⟩, hl⟩
    refine ⟨t.take (n - l.length), ?_⟩
    rw [List.take_append, List.take_of_length_le hl]

/-- `parse_head`'s specification takes exactly a head of the grammar within the crate's bounds at
the start of the octets: `Ok(Some(..))` with that head's minor version, status, field lines and
length. -/
theorem parseHead_some (bs : List Nat) (P : Parsed) :
    parseHead bs = .ok (some P) ↔ ∃ H : Head, H.Grammar ∧ H.Bounded ∧ H.bytes <+: bs ∧
      H.parsed = P := by
  have e : parseHead bs = .ok (some P) ↔ readHead (bs.take headBytesMax) = .ok P := by
    unfold parseHead
    cases h : readHead (bs.take headBytesMax) with
    | ok x => simp
    | error e => cases e <;> simp; split <;> simp
  rw [e, readHead_iff]
  constructor
  · rintro ⟨H, hG, hs, hf, hp, hP⟩
    rw [prefix_take_iff'] at hp
    exact ⟨H, hG, ⟨hs, hf, hp.2⟩, hp.1, hP⟩
  · rintro ⟨H, hG, ⟨hs, hf, hl⟩, hp, hP⟩
    exact ⟨H, hG, hs, hf, (prefix_take_iff' _ _ _).mpr ⟨hp, hl⟩, hP⟩

/-- At most one head of the grammar within the bounds starts the octets, as far as what it holds:
two such heads hold the same. -/
theorem head_unique (bs : List Nat) (H1 H2 : Head) (h1 : H1.Grammar ∧ H1.Bounded ∧ H1.bytes <+: bs)
    (h2 : H2.Grammar ∧ H2.Bounded ∧ H2.bytes <+: bs) : H1.parsed = H2.parsed := by
  have a := (parseHead_some bs H1.parsed).mpr ⟨H1, h1.1, h1.2.1, h1.2.2, rfl⟩
  have b := (parseHead_some bs H2.parsed).mpr ⟨H2, h2.1, h2.2.1, h2.2.2, rfl⟩
  rw [a] at b; simpa using b

/-! ## More octets needed: a longer input could still be a head -/

theorem expect_more {w : Nat} {e : Http1.Head.Error} {l : List Nat}
    (h : expect w e l = .error .more) : l = [] := by
  cases l with
  | nil => rfl
  | cons b r => simp only [expect] at h; split at h <;> simp at h

theorem eol_more {e : Http1.Head.Error} {l : List Nat} (h : eol e l = .error .more) :
    l = [] ∨ l = [13] := by
  cases l with
  | nil => exact Or.inl rfl
  | cons b r =>
    simp only [eol] at h
    split at h
    · rename_i hb; subst hb; rw [expect_more h]; exact Or.inr rfl
    · split at h <;> simp at h

theorem skipEmpty_more (n : Nat) : ∀ bs, bs.length ≤ n → skipEmpty bs = .error .more →
    ∃ es : List Eol, bs = (es.map Eol.bytes).flatten ∨ bs = (es.map Eol.bytes).flatten ++ [13] := by
  induction n with
  | zero =>
    intro bs hn _
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], Or.inl (by simp [this])⟩
  | succ n ih =>
    intro bs hn h
    cases bs with
    | nil => exact ⟨[], Or.inl rfl⟩
    | cons b t =>
      rw [skipEmpty_cons] at h
      split at h
      · rename_i hb
        cases t with
        | nil => exact ⟨[], Or.inr (by simp [hb])⟩
        | cons c t =>
          simp only at h
          split at h
          · rename_i hc
            obtain ⟨es, hes⟩ := ih t (by simp at hn; omega) h
            refine ⟨.crlf :: es, ?_⟩
            rcases hes with hes | hes
            · exact Or.inl (by simp [hb, hc, hes, Eol.bytes])
            · exact Or.inr (by simp [hb, hc, hes, Eol.bytes])
          · simp at h
      · split at h
        · rename_i _ hb
          obtain ⟨es, hes⟩ := ih t (by simp at hn; omega) h
          refine ⟨.lf :: es, ?_⟩
          rcases hes with hes | hes
          · exact Or.inl (by simp [hb, hes, Eol.bytes])
          · exact Or.inr (by simp [hb, hes, Eol.bytes])
        · simp at h

theorem version_more {bs : List Nat} (h : version bs = .error .more) :
    bs.length ≤ 7 ∧ bs = (httpVersion 1).take bs.length := by
  unfold version at h
  split at h
  · split at h
    · simp at h
    · split at h <;> simp at h
  · rename_i h8
    split at h
    · rename_i hp
      have hl : bs.length ≤ 7 := by
        have := congrArg List.length hp
        simp [versionPrefix] at this; omega
      refine ⟨hl, ?_⟩
      conv_lhs => rw [hp]
      have e : versionPrefix = (httpVersion 1).take 7 := rfl
      rw [e, List.take_take, Nat.min_eq_left hl]
    · simp at h

theorem digit_more {l : List Nat} (h : digit l = .error .more) : l = [] := by
  cases l with
  | nil => rfl
  | cons b r => simp only [digit] at h; split at h <;> simp at h

theorem statusCode_more {l : List Nat} (h : statusCode l = .error .more) :
    l.length < 3 ∧ ∀ b ∈ l, isDigit b := by
  unfold statusCode at h
  split at h
  · rename_i e he
    simp at h; subst h
    rw [digit_more he]; simp
  · rename_i a r1 h1
    obtain ⟨x, rfl, hx, rfl⟩ := digit_ok h1
    split at h
    · rename_i e he
      simp at h; subst h
      rw [digit_more he]; simp [hx]
    · rename_i b r2 h2
      obtain ⟨y, rfl, hy, rfl⟩ := digit_ok h2
      split at h
      · rename_i e he
        simp at h; subst h
        rw [digit_more he]; simp [hx, hy]
      · simp at h

theorem reason_more {l : List Nat} (h : reason l = .error .more) :
    ∃ rr, (∀ b ∈ rr, isValueByte b) ∧ (l = rr ∨ l = rr ++ [13]) := by
  induction l with
  | nil => exact ⟨[], by simp, Or.inl rfl⟩
  | cons b r ih =>
    simp only [reason] at h
    split at h
    · rename_i hb; subst hb; rw [expect_more h]; exact ⟨[], by simp, Or.inr rfl⟩
    · split at h
      · simp at h
      · split at h
        · rename_i hv
          obtain ⟨rr, hrr, he⟩ := ih h
          refine ⟨b :: rr, List.forall_mem_cons.mpr ⟨hv, hrr⟩, ?_⟩
          rcases he with he | he
          · exact Or.inl (by rw [he])
          · exact Or.inr (by rw [he]; rfl)
        · simp at h

theorem statusEnd_more {l : List Nat} (h : statusEnd l = .error .more) :
    l = [] ∨ l = [13] ∨
      ∃ rr, (∀ b ∈ rr, isValueByte b) ∧ (l = 32 :: rr ∨ l = 32 :: rr ++ [13]) := by
  cases l with
  | nil => exact Or.inl rfl
  | cons b r =>
    simp only [statusEnd] at h
    split at h
    · rename_i hb; subst hb
      obtain ⟨rr, hrr, he⟩ := reason_more h
      refine Or.inr (Or.inr ⟨rr, hrr, ?_⟩)
      rcases he with he | he
      · exact Or.inl (by rw [he])
      · exact Or.inr (by rw [he]; rfl)
    · split at h
      · rename_i _ hb; subst hb; rw [expect_more h]; exact Or.inr (Or.inl rfl)
      · split at h <;> simp at h

/-- A status line of the grammar, given by its parts. -/
def StatusParts (es : List Eol) (m : Nat) (code : List Nat) (ro : Option (List Nat)) : Prop :=
  m ∈ minors ∧ code.length = 3 ∧ (∀ b ∈ code, isDigit b) ∧
    ∀ rr, ro = some rr → ∀ b ∈ rr, isValueByte b

def statusBytes (es : List Eol) (m : Nat) (code : List Nat) (ro : Option (List Nat)) (el : Eol) :
    List Nat :=
  (es.map Eol.bytes).flatten ++ httpVersion m ++ 32 :: code ++ reasonBytes ro ++ el.bytes

theorem parts_200 : StatusParts es 1 [50, 48, 48] none := by
  refine ⟨by simp [minors], rfl, by decide, by simp⟩

theorem statusLine_more {bs : List Nat} (h : statusLine bs = .error .more) :
    ∃ ext es m code ro el, StatusParts es m code ro ∧ bs ++ ext = statusBytes es m code ro el := by
  unfold statusLine at h
  split at h
  · rename_i e he
    simp at h; subst h
    obtain ⟨es, hes⟩ := skipEmpty_more bs.length bs (le_refl _) he
    rcases hes with hes | hes
    · refine ⟨httpVersion 1 ++ 32 :: [50, 48, 48] ++ [10], es, 1, [50, 48, 48], none, .lf,
        parts_200, ?_⟩
      simp [statusBytes, hes, reasonBytes, Eol.bytes]
    · refine ⟨10 :: (httpVersion 1 ++ 32 :: [50, 48, 48] ++ [10]), es ++ [.crlf], 1,
        [50, 48, 48], none, .lf, parts_200, ?_⟩
      simp [statusBytes, hes, reasonBytes, Eol.bytes]
  · rename_i r1 h1
    obtain ⟨es, hes⟩ := skipEmpty_ok bs.length bs r1 (le_refl _) h1
    split at h
    · rename_i e he
      simp at h; subst h
      obtain ⟨hl, hv⟩ := version_more he
      refine ⟨(httpVersion 1).drop r1.length ++ 32 :: [50, 48, 48] ++ [10], es, 1, [50, 48, 48],
        none, .lf, parts_200, ?_⟩
      have : r1 ++ (httpVersion 1).drop r1.length = httpVersion 1 := by
        calc r1 ++ (httpVersion 1).drop r1.length
            = (httpVersion 1).take r1.length ++ (httpVersion 1).drop r1.length := by rw [← hv]
          _ = httpVersion 1 := List.take_append_drop _ _
      rw [hes]
      simp only [statusBytes, reasonBytes, Eol.bytes, List.append_assoc]
      rw [← List.append_assoc r1, this]
      simp
    · rename_i m r2 h2
      obtain ⟨hm, hv⟩ := version_ok h2
      split at h
      · rename_i e he
        simp at h; subst h
        have hr2 := expect_more he
        refine ⟨32 :: [50, 48, 48] ++ [10], es, m, [50, 48, 48], none, .lf,
          ⟨hm, rfl, by decide, by simp⟩, ?_⟩
        simp [statusBytes, hes, hv, hr2, reasonBytes, Eol.bytes]
      · rename_i r3 h3
        have hr3 := expect_ok h3
        split at h
        · rename_i e he
          simp at h; subst h
          obtain ⟨hl, hd⟩ := statusCode_more he
          refine ⟨List.replicate (3 - r3.length) 48 ++ [10], es, m,
            r3 ++ List.replicate (3 - r3.length) 48, none, .lf,
            ⟨hm, by simp; omega, ?_, by simp⟩, ?_⟩
          · intro b hb
            rcases List.mem_append.mp hb with hb | hb
            · exact hd b hb
            · rw [List.eq_of_mem_replicate hb]; rfl
          · simp [statusBytes, hes, hv, hr3, reasonBytes, Eol.bytes]
        · rename_i c r4 h4
          obtain ⟨code, hl, hd, hc, hcv⟩ := statusCode_ok h4
          split at h
          · rename_i e he
            simp at h; subst h
            have base : bs = (es.map Eol.bytes).flatten ++ httpVersion m ++ 32 :: code ++ r4 := by
              rw [hes, hv, hr3, hc]; simp
            rcases statusEnd_more he with h0 | h0 | ⟨rr, hrr, h0⟩
            · refine ⟨[10], es, m, code, none, .lf, ⟨hm, hl, hd, by simp⟩, ?_⟩
              rw [base, h0]; simp [statusBytes, reasonBytes, Eol.bytes]
            · refine ⟨[10], es, m, code, none, .crlf, ⟨hm, hl, hd, by simp⟩, ?_⟩
              rw [base, h0]; simp [statusBytes, reasonBytes, Eol.bytes]
            · rcases h0 with h0 | h0
              · refine ⟨[10], es, m, code, some rr, .lf, ⟨hm, hl, hd, by simpa using hrr⟩, ?_⟩
                rw [base, h0]; simp [statusBytes, reasonBytes, Eol.bytes]
              · refine ⟨[10], es, m, code, some rr, .crlf, ⟨hm, hl, hd, by simpa using hrr⟩, ?_⟩
                rw [base, h0]; simp [statusBytes, reasonBytes, Eol.bytes]
          · simp at h

theorem value_parts (c : Nat) (s : List Nat) (hcv : isValueByte c = true) (hcw : isWs c = false) :
    FieldValue (trimEnd ((c :: s).takeWhile isValueByte)) ∧
      ∃ A, (c :: s).takeWhile isValueByte = trimEnd ((c :: s).takeWhile isValueByte) ++ A ∧
        ∀ x ∈ A, isWs x = true := by
  obtain ⟨A, hA, hAw, hlast⟩ := trimEnd_split ((c :: s).takeWhile isValueByte)
  refine ⟨⟨?_, ?_, ?_⟩, A, hA, hAw⟩
  · intro x hx
    apply takeWhile_all isValueByte (c :: s) x
    rw [hA]; exact List.mem_append_left _ hx
  · intro x hx
    have hpre : (c :: s).takeWhile isValueByte = c :: s.takeWhile isValueByte := by
      rw [List.takeWhile_cons_of_pos hcv]
    rw [hpre] at hx hA
    cases hT : trimEnd (c :: s.takeWhile isValueByte) with
    | nil => rw [hT] at hx; simp at hx
    | cons y ys =>
      rw [hT] at hA hx; simp at hA hx; rw [← hx, ← hA.1]
      exact value_not_ws hcv hcw
  · intro x hx
    have hxv : isValueByte x = true := by
      apply takeWhile_all isValueByte (c :: s) x
      rw [hA]; exact List.mem_append_left _ (List.mem_of_getLast? hx)
    exact value_not_ws hxv (hlast x hx)

theorem fieldLine_more {b : Nat} {r : List Nat} (hb : isTchar b = true)
    (h : fieldLine (b :: r) = .error .more) :
    ∃ (ext : List Nat) (F : FieldLine), F.Grammar ∧ b :: r ++ ext = F.bytes := by
  unfold fieldLine at h
  set l := b :: r with hl
  have hsplit := List.takeWhile_append_dropWhile (p := isTchar) (l := l)
  have hn0 : l.takeWhile isTchar ≠ [] := by simp [hl, List.takeWhile_cons_of_pos hb]
  split at h
  · rename_i hd
    rw [hd, List.append_nil] at hsplit
    refine ⟨[58, 10], ⟨l, [], [], [], .lf⟩, ⟨by simp [hl], ?_, by simp, ⟨by simp, by simp, by simp⟩,
      by simp⟩, by simp [FieldLine.bytes, Eol.bytes]⟩
    rw [← hsplit]; exact takeWhile_all _ _
  · rename_i c0 r1 hd
    split at h
    · simp at h
    · rename_i h58
      have h58' : c0 = 58 := by simpa using h58
      subst h58'
      have hsw := List.takeWhile_append_dropWhile (p := isWs) (l := r1)
      have h3 : l = l.takeWhile isTchar ++ 58 :: r1 := by rw [← hd, hsplit]
      split at h
      · rename_i hcs
        rw [hcs, List.append_nil] at hsw
        refine ⟨[10], ⟨l.takeWhile isTchar, r1, [], [], .lf⟩, ⟨hn0, takeWhile_all _ _, ?_,
          ⟨by simp, by simp, by simp⟩, by simp⟩, ?_⟩
        · rw [← hsw]; exact takeWhile_all _ _
        · unfold FieldLine.bytes
          conv_lhs => rw [h3]
          simp [Eol.bytes]
      · rename_i c s hcs
        have hcw : isWs c = false := head_dropWhile hcs
        have h1 : r1 = r1.takeWhile isWs ++ (c :: s) := by rw [← hcs, hsw]
        split at h
        · rename_i hcv
          split at h
          · simp at h
          · rename_i e he
            simp at h; subst h
            obtain ⟨hFV, A, hA, hAw⟩ := value_parts c s hcv hcw
            have hvs := List.takeWhile_append_dropWhile (p := isValueByte) (l := c :: s)
            rcases eol_more he with hD | hD
            · refine ⟨[10], ⟨l.takeWhile isTchar, r1.takeWhile isWs,
                trimEnd ((c :: s).takeWhile isValueByte), A, .lf⟩,
                ⟨hn0, takeWhile_all _ _, takeWhile_all _ _, hFV, hAw⟩, ?_⟩
              have h2 : c :: s = trimEnd ((c :: s).takeWhile isValueByte) ++ A := by
                rw [← hA]; conv_lhs => rw [← hvs]
                rw [hD, List.append_nil]
              unfold FieldLine.bytes
              calc l ++ [10]
                  = l.takeWhile isTchar ++ 58 :: (r1.takeWhile isWs ++ (c :: s)) ++ [10] := by
                    conv_lhs => rw [h3]
                    conv_lhs => rw [h1]
                _ = _ := by conv_lhs => rw [h2]
                            simp [Eol.bytes]
            · refine ⟨[10], ⟨l.takeWhile isTchar, r1.takeWhile isWs,
                trimEnd ((c :: s).takeWhile isValueByte), A, .crlf⟩,
                ⟨hn0, takeWhile_all _ _, takeWhile_all _ _, hFV, hAw⟩, ?_⟩
              have h2 : c :: s = trimEnd ((c :: s).takeWhile isValueByte) ++ A ++ [13] := by
                rw [← hA]; conv_lhs => rw [← hvs]
                rw [hD]
              unfold FieldLine.bytes
              calc l ++ [10]
                  = l.takeWhile isTchar ++ 58 :: (r1.takeWhile isWs ++ (c :: s)) ++ [10] := by
                    conv_lhs => rw [h3]
                    conv_lhs => rw [h1]
                _ = _ := by conv_lhs => rw [h2]
                            simp [Eol.bytes]
        · split at h
          · split at h
            · simp at h
            · rename_i e he
              simp at h; subst h
              rcases eol_more he with hD | hD
              · simp at hD
              · refine ⟨[10], ⟨l.takeWhile isTchar, r1.takeWhile isWs, [], [], .crlf⟩,
                  ⟨hn0, takeWhile_all _ _, takeWhile_all _ _, ⟨by simp, by simp, by simp⟩,
                    by simp⟩, ?_⟩
                unfold FieldLine.bytes
                calc l ++ [10]
                  = l.takeWhile isTchar ++ 58 :: (r1.takeWhile isWs ++ (c :: s)) ++ [10] := by
                      conv_lhs => rw [h3]
                      conv_lhs => rw [h1]
                  _ = _ := by rw [hD]; simp [Eol.bytes]
          · simp at h

theorem fieldLinesFuel_more (n : Nat) : ∀ (acc : List (List Nat × List Nat)) (l : List Nat),
    l.length ≤ n → fieldLinesFuel n acc l = .error .more →
    ∃ (ext : List Nat) (FL : List FieldLine) (last : Eol), (∀ F ∈ FL, F.Grammar) ∧
      l ++ ext = (FL.map FieldLine.bytes).flatten ++ last.bytes := by
  induction n with
  | zero =>
    intro acc l hn _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[10], [], .lf, by simp, rfl⟩
  | succ n ih =>
    intro acc l hn h
    cases l with
    | nil => exact ⟨[10], [], .lf, by simp, rfl⟩
    | cons b r =>
      simp only [fieldLinesFuel] at h
      split at h
      · rename_i hb
        split at h
        · simp at h
        · rename_i e he
          simp at h; subst h; subst hb
          rw [expect_more he]
          exact ⟨[10], [], .crlf, by simp, rfl⟩
      · split at h
        · simp at h
        · split at h
          · rename_i _ _ ht
            split at h
            · rename_i f t hf
              split at h
              · simp at h
              · obtain ⟨nm, vl⟩ := f
                obtain ⟨F, hF, hbF, -, -⟩ := fieldLine_ok ht hf
                have hlt := fieldLine_length hf
                obtain ⟨ext, FL, last, hFL, he⟩ := ih _ t (by simp at hn hlt; omega) h
                refine ⟨ext, F :: FL, last, ?_, ?_⟩
                · intro G hG
                  rcases List.mem_cons.mp hG with rfl | hG
                  · exact hF
                  · exact hFL G hG
                · rw [hbF, List.append_assoc, he]; simp
            · rename_i e he
              simp at h; subst h
              obtain ⟨ext, F, hF, he'⟩ := fieldLine_more ht he
              refine ⟨ext ++ [10], [F], .lf, by simpa using hF, ?_⟩
              rw [← List.append_assoc, he']; simp [Eol.bytes]
          · simp at h

/-- Where the reader needs more octets, some longer input is a head of the grammar: the octets are
the start of a head. -/
theorem readHead_more {bs : List Nat} (h : readHead bs = .error .more) :
    ∃ (ext : List Nat) (H : Head), H.Grammar ∧ bs ++ ext = H.bytes := by
  unfold readHead at h
  split at h
  · rename_i e he
    simp at h; subst h
    obtain ⟨ext, es, m, code, ro, el, ⟨hm, hl, hd, hro⟩, hb⟩ := statusLine_more he
    refine ⟨ext ++ [10], ⟨es, m, code, ro, el, [], .lf⟩, ⟨hm, hl, hd, hro, by simp⟩, ?_⟩
    rw [← List.append_assoc, hb]
    simp [statusBytes, Head.bytes, Eol.bytes]
  · rename_i m c r hs
    obtain ⟨es, code, ro, el, hm, h3, hd, hcv, hro, hbs⟩ := statusLine_ok hs
    split at h
    · rename_i e he
      simp at h; subst h
      obtain ⟨ext, FL, last, hFL, he'⟩ := fieldLinesFuel_more _ [] r (le_refl _) he
      refine ⟨ext, ⟨es, m, code, ro, el, FL, last⟩, ⟨hm, h3, hd, hro, hFL⟩, ?_⟩
      rw [hbs]
      simp only [Head.bytes, List.append_assoc]
      rw [he']
    · split at h <;> simp at h

/-! ## Bounds: field lines past `headersMax`, octets past `headBytesMax` -/

theorem statusLine_bytes (es : List Eol) (m : Nat) (code : List Nat) (ro : Option (List Nat))
    (el : Eol) (hP : StatusParts es m code ro) (R : List Nat) :
    statusLine (statusBytes es m code ro el ++ R) = .ok ((m, codeValue code), R) := by
  obtain ⟨hm, h3, hd, hr⟩ := hP
  have e1 : statusBytes es m code ro el ++ R = (es.map Eol.bytes).flatten ++ 72 ::
      ((84 :: 84 :: 80 :: 47 :: 49 :: 46 :: [48 + m]) ++ 32 :: code ++
        reasonBytes ro ++ el.bytes ++ R) := by
    simp [statusBytes, httpVersion]
  unfold statusLine
  rw [e1, skipEmpty_bytes _ _ _ (by omega)]
  simp only
  have e2 : 72 :: ((84 :: 84 :: 80 :: 47 :: 49 :: 46 :: [48 + m]) ++ 32 :: code ++
      reasonBytes ro ++ el.bytes ++ R) =
      httpVersion m ++ (32 :: (code ++ (reasonBytes ro ++ el.bytes ++ R))) := by
    simp [httpVersion]
  rw [e2, version_bytes _ hm]
  simp only [expect, ↓reduceIte]
  rw [statusCode_bytes _ h3 hd]
  simp only
  rw [statusEnd_bytes _ hr]

theorem fieldLinesFuel_many (FL : List FieldLine) (hFL : ∀ F ∈ FL, F.Grammar) (t : List Nat) :
    ∀ (acc : List (List Nat × List Nat)) (n : Nat),
    ((FL.map FieldLine.bytes).flatten ++ t).length ≤ n → acc.length ≤ headersMax →
    headersMax < acc.length + FL.length →
    fieldLinesFuel n acc ((FL.map FieldLine.bytes).flatten ++ t) = .error (.invalid .tooLarge) := by
  induction FL with
  | nil => intro acc n _ h1 h2; simp at h2; omega
  | cons F FL ih =>
    intro acc n hn hc hm
    obtain ⟨hn0, hnt, -⟩ := hFL F (by simp)
    obtain ⟨b, nr, hnm⟩ := List.exists_cons_of_ne_nil hn0
    have hbt : isTchar b = true := hnt b (by simp [hnm])
    have hbe := tchar_not_eol hbt
    have hFb : F.bytes = b :: (nr ++ 58 :: (F.before ++ F.value ++ F.after ++ F.eol.bytes)) := by
      simp [FieldLine.bytes, hnm]
    have hl := fieldLine_bytes_length F
    set R := (FL.map FieldLine.bytes).flatten ++ t with hR
    have e1 : (List.map FieldLine.bytes (F :: FL)).flatten ++ t = F.bytes ++ R := by
      simp [hR]
    rw [e1] at hn ⊢
    cases n with
    | zero => simp only [List.length_append] at hn; omega
    | succ n =>
      have e2 : F.bytes ++ R =
          b :: (nr ++ 58 :: (F.before ++ F.value ++ F.after ++ F.eol.bytes) ++ R) := by
        rw [hFb]; simp
      rw [e2]
      simp only [fieldLinesFuel, hbe.1, hbe.2, hbt, ↓reduceIte]
      rw [← e2, fieldLine_bytes F (hFL F (by simp)) R]
      by_cases hc' : acc.length = headersMax
      · simp [hc']
      · simp only [hc', ↓reduceIte]
        exact ih (fun G hG => hFL G (by simp [hG])) (acc ++ [(F.name, F.value)]) n
          (by simp at hn; omega) (by simp; omega) (by simp at hm ⊢; omega)

/-- `HEADERS_MAX`: a status line of the grammar followed by more than `headersMax` field lines of
the grammar, all within the first `headBytesMax` octets, is refused with `Error.tooLarge`. -/
theorem parseHead_headers_max (bs : List Nat) (es : List Eol) (m : Nat) (code : List Nat)
    (ro : Option (List Nat)) (el : Eol) (hP : StatusParts es m code ro) (FL : List FieldLine)
    (hFL : ∀ F ∈ FL, F.Grammar) (hn : headersMax < FL.length)
    (hp : statusBytes es m code ro el ++ (FL.map FieldLine.bytes).flatten <+: bs)
    (hl : (statusBytes es m code ro el ++ (FL.map FieldLine.bytes).flatten).length ≤ headBytesMax) :
    parseHead bs = .error .tooLarge := by
  obtain ⟨t, rfl⟩ := hp
  set S := statusBytes es m code ro el ++ (FL.map FieldLine.bytes).flatten with hS
  have ht : (S ++ t).take headBytesMax = S ++ t.take (headBytesMax - S.length) := by
    rw [List.take_append, List.take_of_length_le hl]
  unfold parseHead readHead
  rw [ht, hS, List.append_assoc, statusLine_bytes _ _ _ _ _ hP]
  simp only [fieldLines]
  rw [fieldLinesFuel_many FL hFL _ [] _ (le_refl _) (by simp [headersMax]) (by simpa using hn)]

/-- `HEAD_BYTES_MAX`: `parse_head` reads at most the first `headBytesMax` octets; what follows
them never changes the result. -/
theorem parseHead_reads (bs ext : List Nat) (h : headBytesMax ≤ bs.length) :
    parseHead (bs ++ ext) = parseHead bs := by
  unfold parseHead
  rw [List.take_append_of_le_length h]
  have : headBytesMax ≤ (bs ++ ext).length := by simp; omega
  simp only [this, h]

/-- `Ok(None)`: fewer than `headBytesMax` octets, no head of the grammar within the bounds starts
them, and some longer input is a head of the grammar, so more octets could still give a head. -/
theorem parseHead_none {bs : List Nat} (h : parseHead bs = .ok none) :
    bs.length < headBytesMax ∧
      (¬ ∃ H : Head, H.Grammar ∧ H.Bounded ∧ H.bytes <+: bs) ∧
      ∃ (ext : List Nat) (H : Head), H.Grammar ∧ bs ++ ext = H.bytes := by
  have hns : ¬ ∃ H : Head, H.Grammar ∧ H.Bounded ∧ H.bytes <+: bs := by
    rintro ⟨H, hG, hB, hp⟩
    rw [(parseHead_some bs H.parsed).mpr ⟨H, hG, hB, hp, rfl⟩] at h
    simp at h
  unfold parseHead at h
  split at h
  · simp at h
  · rename_i hr
    split at h
    · simp at h
    · rename_i hl
      have hl' : bs.length < headBytesMax := by omega
      rw [List.take_of_length_le (by omega)] at hr
      exact ⟨hl', hns, readHead_more hr⟩
  · simp at h

/-- `Error.tooLarge` from `HEAD_BYTES_MAX`: once the first `headBytesMax` octets are the start of
a head but hold no whole one, the head is refused as too large. -/
theorem parseHead_head_bytes_max (bs : List Nat) (hl : headBytesMax ≤ bs.length)
    (hm : readHead (bs.take headBytesMax) = .error .more) : parseHead bs = .error .tooLarge := by
  unfold parseHead; rw [hm]; simp [hl]

/-! ## Refusals are final: more octets never undo one -/

/-- What a read of more octets gives, against a read of fewer: a value with the same rest plus
the new octets, the same refusal, or anything after `more`. -/
def Ext {α : Type} (e : List Nat) : Read α → Read α → Prop
  | .ok (x, t), r' => r' = .ok (x, t ++ e)
  | .error (.invalid er), r' => r' = .error (.invalid er)
  | .error .more, _ => True

theorem ext_more {α : Type} (e : List Nat) (r' : Read α) : Ext e (.error .more) r' := trivial

theorem split_append (p : Nat → Bool) : ∀ (l e : List Nat) (b : Nat) (r : List Nat),
    l.dropWhile p = b :: r → (l ++ e).dropWhile p = b :: (r ++ e) ∧
      (l ++ e).takeWhile p = l.takeWhile p := by
  intro l
  induction l with
  | nil => intro e b r h; simp at h
  | cons a l ih =>
    intro e b r h
    by_cases ha : p a = true
    · rw [List.dropWhile_cons_of_pos ha] at h
      obtain ⟨h1, h2⟩ := ih e b r h
      simp only [List.cons_append, List.dropWhile_cons_of_pos ha, h1, List.takeWhile_cons_of_pos ha,
        h2, and_self]
    · rw [List.dropWhile_cons_of_neg ha] at h
      simp only [List.cons_append, List.dropWhile_cons_of_neg ha, List.takeWhile_cons_of_neg ha]
      rw [← List.cons_append, h]; simp

theorem expect_ext (w : Nat) (er : Http1.Head.Error) (l e : List Nat) :
    Ext e (expect w er l) (expect w er (l ++ e)) := by
  cases l with
  | nil => trivial
  | cons b r => simp only [expect, List.cons_append]; split <;> simp [Ext]

theorem eol_ext (er : Http1.Head.Error) (l e : List Nat) : Ext e (eol er l) (eol er (l ++ e)) := by
  cases l with
  | nil => trivial
  | cons b r =>
    simp only [eol, List.cons_append]
    split
    · exact expect_ext _ _ _ _
    · split <;> simp [Ext]

theorem skipEmpty_ext (n : Nat) : ∀ l e, l.length ≤ n →
    (skipEmpty l = .ok r → skipEmpty (l ++ e) = .ok (r ++ e)) ∧
    (∀ er, skipEmpty l = .error (.invalid er) → skipEmpty (l ++ e) = .error (.invalid er)) := by
  induction n generalizing r with
  | zero =>
    intro l e hn
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [skipEmpty]
  | succ n ih =>
    intro l e hn
    cases l with
    | nil => simp [skipEmpty]
    | cons b t =>
      simp only [List.cons_append]
      rw [skipEmpty_cons, skipEmpty_cons]
      split
      · cases t with
        | nil => simp
        | cons c t =>
          simp only [List.cons_append]
          split
          · exact ih t e (by simp at hn; omega)
          · simp
      · split
        · exact ih t e (by simp at hn; omega)
        · refine ⟨fun h => ?_, by simp⟩
          simp only [Except.ok.injEq] at h; subst h; rfl

theorem take_of_append_eq {l e Y : List Nat} (h : l ++ e = Y) : l = Y.take l.length := by
  rw [← h]; simp

theorem version_ext (l e : List Nat) : Ext e (version l) (version (l ++ e)) := by
  have hv0 : (httpVersion 0).take 7 = versionPrefix := rfl
  have hv1 : (httpVersion 1).take 7 = versionPrefix := rfl
  by_cases h8 : 8 ≤ l.length
  · have h8' : 8 ≤ (l ++ e).length := by simp; omega
    have ht : (l ++ e).take 8 = l.take 8 := List.take_append_of_le_length h8
    have hd : (l ++ e).drop 8 = l.drop 8 ++ e := List.drop_append_of_le_length h8
    unfold version
    simp only [h8, h8', ↓reduceIte, ht, hd]
    split
    · simp [Ext]
    · split <;> simp [Ext]
  · unfold version
    simp only [h8, ↓reduceIte]
    split
    · trivial
    · rename_i hp
      simp only [Ext]
      have hl7 : l.length ≤ 7 := by omega
      have hte : (l ++ e).take 8 = l ++ e.take (8 - l.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      have key : ∀ k, (httpVersion k).take 7 = versionPrefix →
          ¬ (l ++ e).take 8 = httpVersion k := by
        intro k hk heq
        rw [hte] at heq
        apply hp
        calc l = (httpVersion k).take l.length := take_of_append_eq heq
          _ = ((httpVersion k).take 7).take l.length := by rw [List.take_take, Nat.min_eq_left hl7]
          _ = _ := by rw [hk]
      split
      · rename_i h8'
        simp only [key 0 hv0, key 1 hv1, ↓reduceIte]
      · rename_i h8'
        split
        · rename_i hq
          exfalso; apply hp
          calc l = (versionPrefix.take (l ++ e).length).take l.length := take_of_append_eq hq
            _ = _ := by rw [List.take_take, Nat.min_eq_left (by simp)]
        · rfl

theorem ext_ok {α : Type} {e : List Nat} {r r' : Read α} {x : α} {t : List Nat} (h : Ext e r r')
    (hr : r = .ok (x, t)) : r' = .ok (x, t ++ e) := by
  subst hr; exact h

theorem ext_inv {α : Type} {e : List Nat} {r r' : Read α} {er : Http1.Head.Error} (h : Ext e r r')
    (hr : r = .error (.invalid er)) : r' = .error (.invalid er) := by
  subst hr; exact h

theorem digit_ext (l e : List Nat) : Ext e (digit l) (digit (l ++ e)) := by
  cases l with
  | nil => trivial
  | cons b r => simp only [digit, List.cons_append]; split <;> simp [Ext]

theorem statusCode_ext (l e : List Nat) : Ext e (statusCode l) (statusCode (l ++ e)) := by
  unfold statusCode
  cases h1 : digit l with
  | error s =>
    cases s with
    | more => trivial
    | invalid er => rw [ext_inv (digit_ext l e) h1]; rfl
  | ok p =>
    obtain ⟨a, r⟩ := p
    rw [ext_ok (digit_ext l e) h1]
    simp only
    cases h2 : digit r with
    | error s =>
      cases s with
      | more => trivial
      | invalid er => rw [ext_inv (digit_ext r e) h2]; rfl
    | ok p =>
      obtain ⟨b, r2⟩ := p
      rw [ext_ok (digit_ext r e) h2]
      simp only
      cases h3 : digit r2 with
      | error s =>
        cases s with
        | more => trivial
        | invalid er => rw [ext_inv (digit_ext r2 e) h3]; rfl
      | ok p =>
        obtain ⟨c, r3⟩ := p
        rw [ext_ok (digit_ext r2 e) h3]
        rfl

theorem reason_ext (l e : List Nat) : Ext e (reason l) (reason (l ++ e)) := by
  induction l with
  | nil => trivial
  | cons b r ih =>
    simp only [reason, List.cons_append]
    split
    · exact expect_ext _ _ _ _
    · split
      · simp [Ext]
      · split
        · exact ih
        · simp [Ext]

theorem statusEnd_ext (l e : List Nat) : Ext e (statusEnd l) (statusEnd (l ++ e)) := by
  cases l with
  | nil => trivial
  | cons b r =>
    simp only [statusEnd, List.cons_append]
    split
    · exact reason_ext _ _
    · split
      · exact expect_ext _ _ _ _
      · split <;> simp [Ext]

theorem statusLine_ext (l e : List Nat) : Ext e (statusLine l) (statusLine (l ++ e)) := by
  unfold statusLine
  cases h1 : skipEmpty l with
  | error s =>
    cases s with
    | more => trivial
    | invalid er => rw [(skipEmpty_ext l.length l e (le_refl _) (r := [])).2 er h1]; rfl
  | ok r1 =>
    rw [(skipEmpty_ext l.length l e (le_refl _)).1 h1]
    simp only
    cases h2 : version r1 with
    | error s =>
      cases s with
      | more => trivial
      | invalid er => rw [ext_inv (version_ext r1 e) h2]; rfl
    | ok p =>
      obtain ⟨m, r2⟩ := p
      rw [ext_ok (version_ext r1 e) h2]
      simp only
      cases h3 : expect 32 .version r2 with
      | error s =>
        cases s with
        | more => trivial
        | invalid er => rw [ext_inv (expect_ext _ _ r2 e) h3]; rfl
      | ok p =>
        obtain ⟨u, r3⟩ := p
        rw [ext_ok (expect_ext _ _ r2 e) h3]
        simp only
        cases h4 : statusCode r3 with
        | error s =>
          cases s with
          | more => trivial
          | invalid er => rw [ext_inv (statusCode_ext r3 e) h4]; rfl
        | ok p =>
          obtain ⟨c, r4⟩ := p
          rw [ext_ok (statusCode_ext r3 e) h4]
          simp only
          cases h5 : statusEnd r4 with
          | error s =>
            cases s with
            | more => trivial
            | invalid er => rw [ext_inv (statusEnd_ext r4 e) h5]; rfl
          | ok p =>
            obtain ⟨u, r5⟩ := p
            rw [ext_ok (statusEnd_ext r4 e) h5]
            rfl

theorem fieldLine_ext (l e : List Nat) : Ext e (fieldLine l) (fieldLine (l ++ e)) := by
  unfold fieldLine
  cases hd : l.dropWhile isTchar with
  | nil => trivial
  | cons b r =>
    obtain ⟨h1, h2⟩ := split_append isTchar l e b r hd
    rw [h1, h2]
    simp only
    split
    · simp [Ext]
    · cases hw : r.dropWhile isWs with
      | nil => trivial
      | cons c s =>
        obtain ⟨h3, -⟩ := split_append isWs r e c s hw
        rw [h3]
        simp only
        split
        · cases hv : (c :: s).dropWhile isValueByte with
          | nil => simp only [eol]; trivial
          | cons d u =>
            obtain ⟨h4, h5⟩ := split_append isValueByte (c :: s) e d u hv
            rw [show c :: (s ++ e) = (c :: s) ++ e from rfl, h4, h5]
            cases h6 : eol .header (d :: u) with
            | error st =>
              cases st with
              | more => trivial
              | invalid er => rw [show d :: (u ++ e) = (d :: u) ++ e from rfl,
                  ext_inv (eol_ext _ (d :: u) e) h6]; rfl
            | ok p =>
              obtain ⟨_, t⟩ := p
              rw [show d :: (u ++ e) = (d :: u) ++ e from rfl, ext_ok (eol_ext _ (d :: u) e) h6]
              rfl
        · split
          · rw [show c :: (s ++ e) = (c :: s) ++ e from rfl]
            cases h6 : eol .header (c :: s) with
            | error st =>
              cases st with
              | more => trivial
              | invalid er => rw [ext_inv (eol_ext _ (c :: s) e) h6]; rfl
            | ok p =>
              obtain ⟨_, t⟩ := p
              rw [ext_ok (eol_ext _ (c :: s) e) h6]
              rfl
          · simp [Ext]

theorem fieldLinesFuel_ext (e : List Nat) (n : Nat) : ∀ (acc : List (List Nat × List Nat))
    (l : List Nat), l.length ≤ n →
    Ext e (fieldLinesFuel n acc l) (fieldLinesFuel (n + e.length) acc (l ++ e)) := by
  induction n with
  | zero => intro acc l _; simp only [fieldLinesFuel]; trivial
  | succ n ih =>
    intro acc l hn
    cases l with
    | nil => simp only [fieldLinesFuel]; trivial
    | cons b r =>
      rw [show n + 1 + e.length = (n + e.length) + 1 by omega]
      simp only [fieldLinesFuel, List.cons_append]
      split
      · cases h : expect 10 .header r with
        | error st =>
          cases st with
          | more => trivial
          | invalid er => rw [ext_inv (expect_ext _ _ r e) h]; rfl
        | ok p =>
          obtain ⟨_, t⟩ := p
          rw [ext_ok (expect_ext _ _ r e) h]
          rfl
      · split
        · rfl
        · split
          · rw [show b :: (r ++ e) = (b :: r) ++ e from rfl]
            cases hf : fieldLine (b :: r) with
            | error st =>
              cases st with
              | more => trivial
              | invalid er => rw [ext_inv (fieldLine_ext (b :: r) e) hf]; rfl
            | ok p =>
              obtain ⟨f, t⟩ := p
              rw [ext_ok (fieldLine_ext (b :: r) e) hf]
              simp only
              split
              · rfl
              · have := fieldLine_length hf
                exact ih _ t (by simp at hn this; omega)
          · rfl

/-- More octets after a head keep it, and more octets after a refusal keep that refusal. -/
theorem readHead_ext (l e : List Nat) :
    (∀ P, readHead l = .ok P → readHead (l ++ e) = .ok P) ∧
    (∀ er, readHead l = .error (.invalid er) → readHead (l ++ e) = .error (.invalid er)) := by
  unfold readHead
  cases h1 : statusLine l with
  | error st =>
    cases st with
    | more => simp
    | invalid er =>
      rw [ext_inv (statusLine_ext l e) h1]; simp
  | ok p =>
    obtain ⟨⟨m, c⟩, r⟩ := p
    rw [ext_ok (statusLine_ext l e) h1]
    simp only [fieldLines, List.length_append]
    have hx := fieldLinesFuel_ext e r.length [] r (le_refl _)
    cases h2 : fieldLinesFuel r.length [] r with
    | error st =>
      cases st with
      | more => simp
      | invalid er => rw [ext_inv hx h2]; simp
    | ok p =>
      obtain ⟨fs, t⟩ := p
      rw [ext_ok hx h2]
      simp only
      split
      · simp
      · simp only [Except.ok.injEq, List.length_append]
        refine ⟨?_, by simp⟩
        intro P hP; rw [← hP]; congr 1; omega

/-- Refusals are final: once `parse_head` refuses some octets, it refuses every input they start,
with the same error. -/
theorem parseHead_error_final {bs : List Nat} {er : Http1.Head.Error}
    (h : parseHead bs = .error er) (ext : List Nat) : parseHead (bs ++ ext) = .error er := by
  by_cases hl : headBytesMax ≤ bs.length
  · rw [parseHead_reads bs ext hl, h]
  · have ht : (bs ++ ext).take headBytesMax = bs ++ ext.take (headBytesMax - bs.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    unfold parseHead at h ⊢
    rw [List.take_of_length_le (by omega)] at h
    rw [ht]
    split at h
    · simp at h
    · rename_i hm
      split at h
      · omega
      · simp at h
    · rename_i er' hr
      simp at h; subst h
      rw [(readHead_ext bs _).2 er' hr]

/-- After a refusal no input the octets start begins with a head of the grammar within the
bounds. -/
theorem parseHead_error_no_head {bs : List Nat} {er : Http1.Head.Error}
    (h : parseHead bs = .error er) (ext : List Nat) :
    ¬ ∃ H : Head, H.Grammar ∧ H.Bounded ∧ H.bytes <+: bs ++ ext := by
  rintro ⟨H, hG, hB, hp⟩
  have := parseHead_error_final h ext
  rw [(parseHead_some _ H.parsed).mpr ⟨H, hG, hB, hp, rfl⟩] at this
  simp at this

end http1.HeadProof
