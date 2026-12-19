/-
RFC 8259's grammar is unambiguous: a value denotes one `JVal` (`Den.unique`), and a JSON text one
value (`Document.unique`). A value's last octet is fixed by its own text wherever what follows it
can only follow a value (space, a value separator, a closer, or nothing), so the elements of an
array and the members of an object split one way only.
-/
module
public import Json.Proofs.Denote
public import Json.Proofs.Value
public import Json.Proofs.Whole
@[expose] public section
open Aeneas Aeneas.Std

namespace json.rfc8259

/-- What may follow a value inside a text: space, a value separator, a closer, or nothing. -/
def Follow (r : Text) : Prop :=
  ∀ b ∈ r.head?, isWs b ∨ b.val = 0x2C ∨ b.val = 0x5D ∨ b.val = 0x7D

/-- Two runs of octets `P` holds of, each followed by an octet it doesn't hold of or by nothing,
are equal where their texts are. -/
theorem run_eq {P : Std.U8 → Prop} : ∀ {t t' r r' : Text}, (∀ b ∈ t, P b) → (∀ b ∈ t', P b) →
    (∀ b ∈ r.head?, ¬ P b) → (∀ b ∈ r'.head?, ¬ P b) → t ++ r = t' ++ r' → t = t' ∧ r = r'
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], b :: t', r, r', _, ht', hr, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    subst h
    exact absurd (ht' b (by simp)) (hr b (by simp))
  | b :: t, [], r, r', ht, _, _, hr', h => by
    simp only [List.nil_append, List.cons_append] at h
    subst h
    exact absurd (ht b (by simp)) (hr' b (by simp))
  | b :: t, b' :: t', r, r', ht, ht', hr, hr', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := run_eq (fun x hx => ht x (by simp [hx]))
      (fun x hx => ht' x (by simp [hx])) hr hr' h
    exact ⟨rfl, rfl⟩

/-- Space before an octet that isn't space is the same space. -/
theorem ws_eq {w w' : Text} {b b' : Std.U8} {r r' : Text} (hw : Ws w) (hw' : Ws w') (hb : ¬ isWs b)
    (hb' : ¬ isWs b') (h : w ++ b :: r = w' ++ b' :: r') : w = w' ∧ b = b' ∧ r = r' := by
  obtain ⟨rfl, h2⟩ := run_eq (P := isWs) hw hw' (fun x hx => by cases hx; exact hb)
    (fun x hx => by cases hx; exact hb') h
  injection h2 with h3 h4
  exact ⟨rfl, h3, h4⟩

/-! ## Numbers -/

/-- The octets a number is made of. -/
def isNumOctet (b : Std.U8) : Prop :=
  isDigit b ∨ b.val = 0x2E ∨ b.val = 0x65 ∨ b.val = 0x45 ∨ b.val = 0x2B ∨ b.val = 0x2D

theorem digits_num {ds : Text} (h : Digits ds) : ∀ b ∈ ds, isNumOctet b :=
  fun b hb => .inl (h b hb)

theorem unsigned_num {t : Text} (h : Unsigned t) : ∀ b ∈ t, isNumOctet b := by
  obtain ⟨i, f, e, rfl, hi, hf, he⟩ := h
  intro b hb
  simp only [List.mem_append] at hb
  rcases hb with hb | hb | hb
  · rcases hi with rfl | ⟨d, ds, rfl, h1, h2, hds⟩
    · simp only [List.mem_singleton] at hb; subst hb; left; unfold isDigit; decide
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · left; exact ⟨by omega, h2⟩
      · exact digits_num hds b hb
  · rcases hf with rfl | ⟨d, ds, rfl, hd, hds⟩
    · simp at hb
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · right; left; decide
      · left; exact hd
      · exact digits_num hds b hb
  · rcases he with rfl | ⟨m, sign, d, ds, rfl, hm, hs, hd, hds⟩
    · simp at hb
    · simp only [List.mem_cons, List.mem_append] at hb
      rcases hb with rfl | (hb | rfl | hb)
      · rcases hm with rfl | rfl
        · right; right; left; decide
        · right; right; right; left; decide
      · rcases hs with rfl | rfl | rfl
        · simp at hb
        · simp only [List.mem_singleton] at hb; subst hb
          right; right; right; right; right; decide
        · simp only [List.mem_singleton] at hb; subst hb
          right; right; right; right; left; decide
      · left; exact hd
      · exact digits_num hds b hb

theorem number_num {t : Text} (h : Number t) : ∀ b ∈ t, isNumOctet b := by
  rcases h with h | ⟨u, rfl, h⟩
  · exact unsigned_num h
  · intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · right; right; right; right; right; decide
    · exact unsigned_num h b hb

theorem follow_not_num {r : Text} (h : Follow r) : ∀ b ∈ r.head?, ¬ isNumOctet b := by
  intro b hb hn
  have := h b hb
  unfold isWs at this
  unfold isNumOctet isDigit at hn
  omega

/-! ## Strings -/

theorem simple_not_u {b : Std.U8} {c : Nat} (h : simpleEscape b = some c) : b.val ≠ 0x75 := by
  intro hb
  unfold simpleEscape at h
  simp only [hb] at h
  simp at h

/-- An escape's octets are fixed by its first. -/
theorem escape_eq {e e' x x' : Text} (h : Escape e) (h' : Escape e') (hx : e ++ x = e' ++ x') :
    e = e' ∧ x = x' := by
  rcases h with ⟨b, c, rfl, hb⟩ | ⟨hh, n, rfl, ⟨a1, a2, a3, a4, -, -, -, -, rfl, -⟩⟩ <;>
    rcases h' with ⟨b', c', rfl, hb'⟩ | ⟨hh', n', rfl, ⟨d1, d2, d3, d4, -, -, -, -, rfl, -⟩⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨rfl, rfl⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    exact absurd (by decide) (simple_not_u hb)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    exact absurd (by decide) (simple_not_u hb')
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hx
    obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨rfl, rfl⟩

/-- A string's characters end at its first unescaped quotation mark. -/
theorem chars_eq : ∀ {cs cs' r r' : Text}, Chars cs → Chars cs' →
    cs ++ 0x22#u8 :: r = cs' ++ 0x22#u8 :: r' → cs = cs' ∧ r = r'
  | _, _, _, _, .nil, .nil, h => by simpa using h
  | _, _, _, _, .nil, .unescaped _ hq _ _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd (by decide) hq
  | _, _, _, _, .nil, .escape _ _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | _, _, _, _, .unescaped _ hq _ _, .nil, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd (by decide) hq
  | _, _, _, _, .unescaped _ _ _ ht, .unescaped _ _ _ ht', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := chars_eq ht ht' h
    exact ⟨rfl, rfl⟩
  | _, _, _, _, .unescaped _ _ hs _, .escape _ _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd (by decide) hs
  | _, _, _, _, .escape _ _, .nil, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | _, _, _, _, .escape _ _, .unescaped _ _ hs _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h, -⟩ := h
    subst h
    exact absurd (by decide) hs
  | _, _, _, _, .escape he ht, .escape he' ht', h => by
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    obtain ⟨rfl, h2⟩ := escape_eq he he' h
    obtain ⟨rfl, rfl⟩ := chars_eq ht ht' h2
    exact ⟨rfl, rfl⟩

/-- A member's name and separator end where the text says. -/
theorem name_eq {n n' cs cs' x x' : Text} (h : NameDen n cs) (h' : NameDen n' cs')
    (hx : n ++ x = n' ++ x') : n = n' ∧ cs = cs' ∧ x = x' := by
  obtain ⟨w, u, rfl, hw, hc, hu⟩ := h
  obtain ⟨w', u', rfl, hw', hc', hu'⟩ := h'
  simp only [List.append_assoc, List.cons_append] at hx
  obtain ⟨rfl, -, hx⟩ := ws_eq (b := 0x22#u8) (b' := 0x22#u8) hw hw' (by decide) (by decide) hx
  obtain ⟨rfl, hx⟩ := chars_eq hc hc' hx
  obtain ⟨rfl, -, rfl⟩ := ws_eq (b := 0x3A#u8) (b' := 0x3A#u8) hu hu' (by decide) (by decide)
    (by simpa using hx)
  exact ⟨rfl, rfl, rfl⟩

/-! ## A string's characters stand for one string -/

theorem hex4_length {h : Text} {n : Nat} (hh : Hex4 h n) : h.length = 4 := by
  obtain ⟨a, b, c, d, -, -, -, -, rfl, -⟩ := hh; rfl

theorem hex4_eq {h : Text} {n n' : Nat} (hh : Hex4 h n) (hh' : Hex4 h n') : n = n' := by
  obtain ⟨a, b, c, d, x, y, z, w, rfl, hx, hy, hz, hw, rfl⟩ := hh
  obtain ⟨a', b', c', d', x', y', z', w', he, hx', hy', hz', hw', rfl⟩ := hh'
  obtain ⟨rfl, rfl, rfl, rfl⟩ : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by simpa using he
  simp_all

/-- An escape and the character it stands for are fixed by the text. -/
theorem decodes_eq {e e' t t' : Text} {c c' : Nat} (h : Decodes e c) (h' : Decodes e' c')
    (ht : e ++ t = e' ++ t') : e = e' ∧ c = c' ∧ t = t' := by
  cases h with
  | simple hb =>
    cases h' with
    | simple hb' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      rw [hb] at hb'; cases hb'; exact ⟨rfl, rfl, rfl⟩
    | basic _ _ | pair _ _ _ _ _ _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      exact absurd (by decide) (simple_not_u hb)
  | basic hh hn =>
    cases h' with
    | simple hb' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      exact absurd (by decide) (simple_not_u hb')
    | basic hh' _ =>
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := List.append_inj ht.2 (by rw [hex4_length hh, hex4_length hh'])
      exact ⟨rfl, hex4_eq hh hh', rfl⟩
    | pair hh' _ h1 h2 _ _ =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at ht
      obtain ⟨rfl, -⟩ := List.append_inj ht.2 (by rw [hex4_length hh, hex4_length hh'])
      have := hex4_eq hh hh'
      subst this
      exact absurd ⟨h1, by omega⟩ hn
  | pair hh hl h1 h2 h3 h4 =>
    cases h' with
    | simple hb' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      exact absurd (by decide) (simple_not_u hb')
    | basic hh' hn =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at ht
      obtain ⟨rfl, -⟩ := List.append_inj ht.2.symm (by rw [hex4_length hh, hex4_length hh'])
      have := hex4_eq hh hh'
      subst this
      exact absurd ⟨h1, by omega⟩ hn
    | pair hh' hl' _ _ _ _ =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at ht
      obtain ⟨rfl, ht2⟩ := List.append_inj ht.2 (by rw [hex4_length hh, hex4_length hh'])
      injection ht2 with _ ht3
      injection ht3 with _ ht4
      obtain ⟨rfl, rfl⟩ := List.append_inj ht4 (by rw [hex4_length hl, hex4_length hl'])
      rw [hex4_eq hh hh', hex4_eq hl hl']
      exact ⟨rfl, rfl, rfl⟩

/-- **A string's characters stand for one string.** -/
theorem Unescapes.unique {cs d d' : Text} (h : Unescapes cs d) (h' : Unescapes cs d') : d = d' := by
  induction h generalizing d' with
  | nil => cases h'; rfl
  | @plain b t d _ _ hs _ ih =>
    generalize hcs : b :: t = cs at h'
    cases h' with
    | nil => simp at hcs
    | plain _ _ _ ht' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      rw [ih ht']
    | escape _ _ =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, -⟩ := hcs; exact absurd (by decide) hs
  | @escape e c t d he _ ih =>
    generalize hcs : 0x5C#u8 :: (e ++ t) = cs at h'
    cases h' with
    | nil => simp at hcs
    | plain _ _ hs _ =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, -⟩ := hcs; exact absurd (by decide) hs
    | escape he' ht' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl, rfl⟩ := decodes_eq he he' hcs.2
      rw [ih ht']

/-! ## Arrays and objects, read from the left -/

/-- `DenElements` read from its first element. -/
inductive ElemsR : Text → List JVal → Prop
  | one {w v u j} : Ws w → Den v j → Ws u → ElemsR (w ++ (v ++ u)) [j]
  | cons {w v u j t es} : Ws w → Den v j → Ws u → ElemsR t es →
      ElemsR (w ++ (v ++ (u ++ 0x2C#u8 :: t))) (j :: es)

/-- `DenMembers` read from its first member. -/
inductive MemsR : Text → List (Text × JVal) → Prop
  | one {n cs w v u j} : NameDen n cs → Ws w → Den v j → Ws u →
      MemsR (n ++ (w ++ (v ++ u))) [(cs, j)]
  | cons {n cs w v u j t ms} : NameDen n cs → Ws w → Den v j → Ws u → MemsR t ms →
      MemsR (n ++ (w ++ (v ++ (u ++ 0x2C#u8 :: t)))) ((cs, j) :: ms)

theorem ElemsR.snoc {w v u j} (hw : Ws w) (hv : Den v j) (hu : Ws u) :
    ∀ {t es}, ElemsR t es → ElemsR (t ++ 0x2C#u8 :: (w ++ (v ++ u))) (es ++ [j])
  | _, _, .one hw0 hv0 hu0 => by
    have := ElemsR.cons hw0 hv0 hu0 (.one hw hv hu)
    simpa using this
  | _, _, .cons hw0 hv0 hu0 ht => by
    have := ElemsR.cons hw0 hv0 hu0 (ElemsR.snoc hw hv hu ht)
    simpa using this

theorem MemsR.snoc {n cs w v u j} (hn : NameDen n cs) (hw : Ws w) (hv : Den v j) (hu : Ws u) :
    ∀ {t ms}, MemsR t ms → MemsR (t ++ 0x2C#u8 :: (n ++ (w ++ (v ++ u)))) (ms ++ [(cs, j)])
  | _, _, .one hn0 hw0 hv0 hu0 => by
    have := MemsR.cons hn0 hw0 hv0 hu0 (.one hn hw hv hu)
    simpa using this
  | _, _, .cons hn0 hw0 hv0 hu0 ht => by
    have := MemsR.cons hn0 hw0 hv0 hu0 (MemsR.snoc hn hw hv hu ht)
    simpa using this

theorem DenElements.left {t es} : DenElements t es → ElemsR t es
  | .one hw hv hu => .one hw hv hu
  | .more ht hw hv hu => ht.left.snoc hw hv hu

theorem DenMembers.left {t ms} : DenMembers t ms → MemsR t ms
  | .one hn hw hv hu => .one hn hw hv hu
  | .more ht hn hw hv hu => ht.left.snoc hn hw hv hu

/-! ## One value, one denotation -/

/-- Below length `n`, a value followed by what may follow one is fixed with its denotation. -/
def Fixed (n : Nat) : Prop :=
  ∀ {v j r v' j' r'}, (v ++ r).length < n → Den v j → Den v' j' → v ++ r = v' ++ r' →
    Follow r → Follow r' → v = v' ∧ j = j'

theorem follow_sep {u : Text} {c : Std.U8} {x : Text} (hu : Ws u)
    (hc : c.val = 0x2C ∨ c.val = 0x5D ∨ c.val = 0x7D) : Follow (u ++ c :: x) := by
  cases u with
  | nil => intro b hb; simp at hb; subst hb; right; exact hc
  | cons a u => intro b hb; simp at hb; subst hb; left; exact hu _ (by simp)

theorem den_head {v j} (h : Den v j) : ∃ b x, v = b :: x ∧ ¬ isWs b ∧ b ≠ 0x5D#u8 :=
  scan.value_head h.value

theorem sep_not_ws {c : Std.U8} (hc : c.val = 0x2C ∨ c.val = 0x5D ∨ c.val = 0x7D) : ¬ isWs c := by
  unfold isWs; omega

/-- An element, its space and what follows it, read twice: the same element. -/
theorem element_eq {n} (ih : Fixed n) {w v u w' v' u' x x' : Text} {j j' : JVal} {c c' : Std.U8}
    (hw : Ws w) (hv : Den v j) (hu : Ws u) (hw' : Ws w') (hv' : Den v' j') (hu' : Ws u')
    (hc : c.val = 0x2C ∨ c.val = 0x5D ∨ c.val = 0x7D)
    (hc' : c'.val = 0x2C ∨ c'.val = 0x5D ∨ c'.val = 0x7D)
    (hl : (w ++ (v ++ (u ++ c :: x))).length < n)
    (h : w ++ (v ++ (u ++ c :: x)) = w' ++ (v' ++ (u' ++ c' :: x'))) :
    w = w' ∧ v = v' ∧ j = j' ∧ u = u' ∧ c = c' ∧ x = x' := by
  obtain ⟨b, y, hvy, hb, -⟩ := den_head hv
  obtain ⟨b', y', hvy', hb', -⟩ := den_head hv'
  have h1 := h
  rw [hvy, hvy'] at h1
  simp only [List.cons_append] at h1
  obtain ⟨rfl, -, -⟩ := ws_eq hw hw' hb hb' h1
  have h2 := List.append_cancel_left h
  obtain ⟨rfl, rfl⟩ := ih (by simp only [List.length_append] at hl ⊢; omega) hv hv' h2
    (follow_sep hu hc) (follow_sep hu' hc')
  have h3 := List.append_cancel_left h2
  obtain ⟨rfl, rfl, rfl⟩ := ws_eq hu hu' (sep_not_ws hc) (sep_not_ws hc') h3
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A member, read twice: the same member. -/
theorem member_eq {n} (ih : Fixed n) {nm nm' cs cs' w v u w' v' u' x x' : Text} {j j' : JVal}
    {c c' : Std.U8} (hn : NameDen nm cs) (hw : Ws w) (hv : Den v j) (hu : Ws u)
    (hn' : NameDen nm' cs') (hw' : Ws w') (hv' : Den v' j') (hu' : Ws u')
    (hc : c.val = 0x2C ∨ c.val = 0x5D ∨ c.val = 0x7D)
    (hc' : c'.val = 0x2C ∨ c'.val = 0x5D ∨ c'.val = 0x7D)
    (hl : (nm ++ (w ++ (v ++ (u ++ c :: x)))).length < n)
    (h : nm ++ (w ++ (v ++ (u ++ c :: x))) = nm' ++ (w' ++ (v' ++ (u' ++ c' :: x')))) :
    nm = nm' ∧ cs = cs' ∧ w = w' ∧ v = v' ∧ j = j' ∧ u = u' ∧ c = c' ∧ x = x' := by
  obtain ⟨rfl, rfl, h2⟩ := name_eq hn hn' h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := element_eq ih hw hv hu hw' hv' hu' hc hc'
    (by simp only [List.length_append] at hl ⊢; omega) h2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem elems_eq {n} (ih : Fixed n) : ∀ {t es t' es' r r'}, ElemsR t es → ElemsR t' es' →
    (t ++ 0x5D#u8 :: r).length < n → t ++ 0x5D#u8 :: r = t' ++ 0x5D#u8 :: r' → t = t' ∧ es = es'
  | _, _, _, _, _, _, .one hw hv hu, .one hw' hv' hu', hl, h => by
    simp only [List.append_assoc] at h hl
    obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := element_eq ih hw hv hu hw' hv' hu' (by decide) (by decide) hl h
    exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, .one hw hv hu, .cons hw' hv' hu' _, hl, h => by
    simp only [List.append_assoc] at h hl
    obtain ⟨-, -, -, -, hc, -⟩ := element_eq ih hw hv hu hw' hv' hu' (by decide) (by decide) hl h
    exact absurd hc (by decide)
  | _, _, _, _, _, _, .cons hw hv hu _, .one hw' hv' hu', hl, h => by
    simp only [List.append_assoc] at h hl
    obtain ⟨-, -, -, -, hc, -⟩ := element_eq ih hw hv hu hw' hv' hu' (by decide) (by decide) hl h
    exact absurd hc (by decide)
  | _, _, _, _, _, _, .cons hw hv hu ht, .cons hw' hv' hu' ht', hl, h => by
    simp only [List.append_assoc] at h hl
    obtain ⟨rfl, rfl, rfl, rfl, -, hx⟩ := element_eq ih hw hv hu hw' hv' hu' (by decide) (by decide) hl h
    obtain ⟨rfl, rfl⟩ := elems_eq ih ht ht' (by simp only [List.length_append, List.length_cons] at hl ⊢; omega) hx
    exact ⟨rfl, rfl⟩

theorem mems_eq {n} (ih : Fixed n) : ∀ {t ms t' ms' r r'}, MemsR t ms → MemsR t' ms' →
    (t ++ 0x7D#u8 :: r).length < n → t ++ 0x7D#u8 :: r = t' ++ 0x7D#u8 :: r' → t = t' ∧ ms = ms'
  | _, _, _, _, _, _, .one hn hw hv hu, .one hn' hw' hv' hu', hl, h => by
    simp only [List.append_assoc] at h hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -, -⟩ :=
      member_eq ih hn hw hv hu hn' hw' hv' hu' (by decide) (by decide) hl h
    exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, .one hn hw hv hu, .cons hn' hw' hv' hu' _, hl, h => by
    simp only [List.append_assoc] at h hl
    obtain ⟨-, -, -, -, -, -, hc, -⟩ :=
      member_eq ih hn hw hv hu hn' hw' hv' hu' (by decide) (by decide) hl h
    exact absurd hc (by decide)
  | _, _, _, _, _, _, .cons hn hw hv hu _, .one hn' hw' hv' hu', hl, h => by
    simp only [List.append_assoc] at h hl
    obtain ⟨-, -, -, -, -, -, hc, -⟩ :=
      member_eq ih hn hw hv hu hn' hw' hv' hu' (by decide) (by decide) hl h
    exact absurd hc (by decide)
  | _, _, _, _, _, _, .cons hn hw hv hu ht, .cons hn' hw' hv' hu' ht', hl, h => by
    simp only [List.append_assoc] at h hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -, hx⟩ :=
      member_eq ih hn hw hv hu hn' hw' hv' hu' (by decide) (by decide) hl h
    obtain ⟨rfl, rfl⟩ := mems_eq ih ht ht' (by simp only [List.length_append, List.length_cons] at hl ⊢; omega) hx
    exact ⟨rfl, rfl⟩

/-- Which value a denotation is, and the octet each kind starts with. -/
def kind : JVal → Nat
  | .null => 0 | .tru => 1 | .fls => 2 | .num _ => 3 | .str _ => 4 | .arr _ => 5 | .obj _ => 6

def headKind (b : Std.U8) : Nat :=
  if b.val = 0x6E then 0 else if b.val = 0x74 then 1 else if b.val = 0x66 then 2
  else if b.val = 0x22 then 4 else if b.val = 0x5B then 5 else if b.val = 0x7B then 6 else 3

theorem den_kind {v j} (h : Den v j) : ∃ b x, v = b :: x ∧ headKind b = kind j := by
  cases h
  case number h =>
    obtain ⟨b, x, rfl, -, -⟩ := scan.value_head (Den.number h).value
    have hb := number_num h b (by simp)
    refine ⟨b, x, rfl, ?_⟩
    unfold isNumOctet isDigit at hb
    simp only [headKind, kind]
    split_ifs <;> omega
  all_goals exact ⟨_, _, rfl, rfl⟩

theorem fixed : ∀ n, Fixed n
  | 0 => fun hl => absurd hl (Nat.not_lt_zero _)
  | n + 1 => fun hl hv hv' h hr hr' => by
    rename_i v j r v' j' r'
    have ih : Fixed n := fixed n
    have hk : kind j = kind j' := by
      obtain ⟨b, x, rfl, hb⟩ := den_kind hv
      obtain ⟨b', x', rfl, hb'⟩ := den_kind hv'
      simp only [List.cons_append, List.cons.injEq] at h
      rw [← hb, ← hb', h.1]
    cases hv <;> cases hv' <;> (try (simp [kind] at hk; done))
    case null.null | tru.tru | fls.fls => exact ⟨rfl, rfl⟩
    case number.number h1 h2 =>
      obtain ⟨rfl, -⟩ := run_eq (number_num h1) (number_num h2) (follow_not_num hr)
        (follow_not_num hr') h
      exact ⟨rfl, rfl⟩
    case string.string c1 h1 c2 h2 =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := chars_eq h1 h2 h.2
      exact ⟨rfl, rfl⟩
    case noElements.noElements w1 h1 w2 h2 | noMembers.noMembers w1 h1 w2 h2 =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨rfl, -, -⟩ := ws_eq h1 h2 (by decide) (by decide) h.2
      exact ⟨rfl, rfl⟩
    case noElements.array w1 h1 t2 es2 h2 =>
      obtain ⟨w, c, x, rfl, hw, hc, hne⟩ := scan.elements_head h2.elements
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨-, hc', -⟩ := ws_eq h1 hw (by decide) hc h.2
      exact absurd hc'.symm hne
    case array.noElements t1 es1 h1 w2 h2 =>
      obtain ⟨w, c, x, rfl, hw, hc, hne⟩ := scan.elements_head h1.elements
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨-, hc', -⟩ := ws_eq hw h2 hc (by decide) h.2
      exact absurd hc' hne
    case noMembers.object w1 h1 t2 ms2 h2 =>
      obtain ⟨w, x, rfl, hw⟩ := scan.members_head h2.members
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨-, hc', -⟩ := ws_eq h1 hw (by decide) (by decide) h.2
      exact absurd hc' (by decide)
    case object.noMembers t1 ms1 h1 w2 h2 =>
      obtain ⟨w, x, rfl, hw⟩ := scan.members_head h1.members
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨-, hc', -⟩ := ws_eq hw h2 (by decide) (by decide) h.2
      exact absurd hc' (by decide)
    case array.array t1 es1 h1 t2 es2 h2 =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := elems_eq ih h1.left h2.left
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega) h.2
      exact ⟨rfl, rfl⟩
    case object.object t1 ms1 h1 t2 ms2 h2 =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := mems_eq ih h1.left h2.left
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega) h.2
      exact ⟨rfl, rfl⟩

/-- **A value denotes one `JVal`.** -/
theorem Den.unique {v j j'} (h : Den v j) (h' : Den v j') : j = j' :=
  (fixed _ (Nat.lt_succ_self _) (r := []) (r' := []) h h' rfl (by simp [Follow])
    (by simp [Follow])).2

/-- **A JSON text denotes one `JVal`.** -/
theorem _root_.json.read.Document.unique {b : Text} {j j' : JVal} (h : read.Document b j)
    (h' : read.Document b j') : j = j' := by
  obtain ⟨w, v, u, rfl, hw, hv, hu⟩ := h
  obtain ⟨w', v', u', hb, hw', hv', hu'⟩ := h'
  obtain ⟨b1, x1, rfl, hb1, -⟩ := den_head hv
  obtain ⟨b2, x2, rfl, hb2, -⟩ := den_head hv'
  simp only [List.append_assoc, List.cons_append] at hb
  obtain ⟨rfl, rfl, hb⟩ := ws_eq hw hw' hb1 hb2 hb
  have hf : ∀ {u : Text}, Ws u → Follow u := fun hu b hb => .inl (hu b (List.mem_of_mem_head? hb))
  exact (fixed _ (Nat.lt_succ_self _) hv hv' (by simpa using hb) (hf hu) (hf hu')).2

end json.rfc8259

namespace json.read
open rfc8259

/-- **`from_slice`, of the one value the text denotes.** Where `from_slice` answers `Ok x`, the bytes
are a JSON text and `R` relates its one denotation to `x`. -/
theorem from_slice_sound_unique {T : Type} (DI : de.Decode T) {R : JVal → T → Prop}
    (hT : DecodeSound DI.decode R) (hw : ∀ s, DI.decode_text_whole s = Result.ok none)
    {bytes : Slice Std.U8} {x : T} (fits : scan.Fits bytes) (h : from_slice DI bytes = Result.ok (.Ok x)) :
    (∃ j, Document bytes.val j) ∧ ∀ j, Document bytes.val j → R j x := by
  obtain ⟨j, hd, hr⟩ := from_slice_sound DI hT hw fits h
  exact ⟨⟨j, hd⟩, fun j' hd' => Document.unique hd hd' ▸ hr⟩

end json.read
