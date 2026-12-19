import X509Verify.Proofs.Reader

/-!
# The library's loops

One theorem for each generic loop of `scan.rs`. `components` is the specification's `sequenceOf`.
The loops that read a list again range over the elements of a list that decoded (`Elems`), and the
index loops over the indices below a count.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## A list as its components -/

/-- `p` reads the components `l` from `s` and leaves `r`. -/
inductive Taken {β : Type} (p : Parser β) : List β → Bytes → Bytes → Prop
  | nil (s : Bytes) : Taken p [] s s
  | cons {b : β} {l : List β} {s m r : Bytes} (hs : s ≠ []) (h : p s = .ok (b, m))
      (t : Taken p l m r) : Taken p (b :: l) s r

theorem Taken.snoc {β : Type} {p : Parser β} {l : List β} {s m r : Bytes} {b : β}
    (h : Taken p l s m) (hm : m ≠ []) (hb : p m = .ok (b, r)) : Taken p (l ++ [b]) s r := by
  induction h with
  | nil s => exact .cons hm hb (.nil r)
  | cons hs h _ ih => exact .cons hs h (ih hm hb)

theorem manyOf_cons {β : Type} (p : Parser β) (n : Nat) {s : Bytes} (hs : s ≠ []) :
    manyOf p (n + 1) s = (p s >>= fun x => manyOf p n x.2 >>= fun y => .ok (x.1 :: y.1, y.2)) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b s => rfl

theorem manyOf_nil {β : Type} (p : Parser β) (n : Nat) : manyOf p n [] = .ok ([], []) := by
  cases n <;> rfl

theorem manyOf_taken {β : Type} {p : Parser β} {l : List β} {s r : Bytes} (h : Taken p l s r)
    (n : Nat) : manyOf p (l.length + n) s = (manyOf p n r >>= fun y => .ok (l ++ y.1, y.2)) := by
  induction h with
  | nil s => simp only [List.length_nil, Nat.zero_add, List.nil_append]; cases manyOf p n s <;> rfl
  | cons hs h _ ih =>
    rw [List.length_cons, show ∀ a : Nat, a + 1 + n = (a + n) + 1 by intro a; omega,
      manyOf_cons p _ hs, h, cert_bind_ok]
    simp only [ih]
    rename_i r _
    cases manyOf p n r <;> rfl

theorem manyOf_ok {β : Type} {p : Parser β} : ∀ {n : Nat} {s r : Bytes} {l : List β},
    manyOf p n s = .ok (l, r) → r = [] ∧ Taken p l s [] ∧ l.length ≤ n
  | 0, s, r, l, h => by
    cases s with
    | nil => cases h; exact ⟨rfl, .nil _, le_refl _⟩
    | cons b s => cases h
  | n + 1, [], r, l, h => by cases h; exact ⟨rfl, .nil _, by simp⟩
  | n + 1, b :: s, r, l, h => by
    rw [manyOf_cons p n (by simp)] at h
    cases hp : p (b :: s) with
    | error e => rw [hp] at h; cases h
    | ok x =>
      rw [hp, cert_bind_ok] at h
      cases hm : manyOf p n x.2 with
      | error e => rw [hm] at h; cases h
      | ok y =>
        rw [hm, cert_bind_ok] at h
        obtain ⟨y1, y2⟩ := y
        cases h
        obtain ⟨h1, h2, h3⟩ := manyOf_ok hm
        exact ⟨h1, .cons (by simp) hp h2, by simpa using h3⟩

theorem sequenceOf_ok {β : Type} {p : Parser β} {s : Bytes} {l : List β}
    (h : sequenceOf p s = .ok l) : Taken p l s [] ∧ l.length ≤ maxElements := by
  unfold sequenceOf at h
  rw [parseAll_eq] at h
  cases hm : manyOf p maxElements s with
  | error e => rw [hm] at h; cases h
  | ok y =>
    rw [hm, cert_bind_ok] at h
    obtain ⟨y1, y2⟩ := y
    obtain ⟨rfl, h2, h3⟩ := manyOf_ok hm
    cases h
    exact ⟨h2, h3⟩

theorem sequenceOf_taken {β : Type} {p : Parser β} {s : Bytes} {l : List β}
    (h : Taken p l s []) (hl : l.length ≤ maxElements) : sequenceOf p s = .ok l := by
  unfold sequenceOf
  rw [parseAll_eq, show maxElements = l.length + (maxElements - l.length) by omega, manyOf_taken h,
    manyOf_nil]
  simp [cert_bind_ok]

/-! ## `components` is `sequenceOf` -/

theorem max_elements : der.MAX_ELEMENTS.val = maxElements := by
  simp [der.MAX_ELEMENTS, maxElements]

/-- What reading a list returns: its components, or the specification's refusal. -/
def Listed {β S : Type} (Inv : List β → S → Prop)
    (x : core.result.Result Std.Usize error.Error × S) (s : Except X509.Spec.Error (List β)) : Prop :=
  Match (fun n l => n.val = l.length ∧ Inv l x.2) x.1 s

/-- What reading one component returns. -/
def Component {β S : Type} (Inv : List β → S → Prop) (l : List β)
    (x : core.result.Result Unit error.Error × reader.Reader × S)
    (s : Except X509.Spec.Error (β × Bytes)) : Prop :=
  Match (fun _ b => InBounds x.2.1 ∧ left x.2.1 = b.2 ∧ Inv (l ++ [b.1]) x.2.2) x.1 s

theorem components_spec {β S T : Type} (inst : scan.Component T S) (comp : T)
    (contents : Slice Std.U8) (st : S) (p : Parser β) (Inv : List β → S → Prop) (h0 : Inv [] st)
    (hstep : ∀ (r : reader.Reader) (count : Std.Usize) (l : List β) (s : S), InBounds r →
      count.val = l.length → l.length < maxElements → Taken p l (bytes contents.val) (left r) →
      Inv l s → inst.read comp r count s ⦃ x => Component Inv l x (p (left r)) ⦄) :
    scan.components inst contents comp st ⦃ x =>
      Listed Inv x (sequenceOf p (bytes contents.val)) ⦄ := by
  unfold scan.components
  rw [new_spec, bind_ok]
  unfold scan.components_loop
  apply loop.spec_decr_nat (fun (s : S × reader.Reader × Std.Usize) => maxElements - s.2.2.val)
    (fun s => ∃ l : List β, InBounds s.2.1 ∧ s.2.2.val = l.length ∧ l.length ≤ maxElements ∧
      Taken p l (bytes contents.val) (left s.2.1) ∧ Inv l s.1)
  · rintro ⟨s, r, count⟩ ⟨l, hb, hc, hl, ht, hi⟩
    simp only at hb hc ht hi ⊢
    unfold scan.components_loop.body
    rw [is_empty_spec hb, bind_ok]
    by_cases hnil : left r = []
    · simp only [hnil, decide_true, ite_true, WP.spec_ok]
      rw [hnil] at ht
      rw [sequenceOf_taken ht hl]
      exact ⟨hc, hi⟩
    simp only [hnil, decide_false, Bool.false_eq_true, ite_false]
    have hmany : sequenceOf p (bytes contents.val) =
        (manyOf p (maxElements - l.length) (left r) >>= fun y =>
          if y.2 = [] then .ok (l ++ y.1) else .error (.der .trailingData)) := by
      unfold sequenceOf
      rw [parseAll_eq]
      conv => lhs; rw [show maxElements = l.length + (maxElements - l.length) by omega,
        manyOf_taken ht]
      cases manyOf p (maxElements - l.length) (left r) <;> rfl
    by_cases hm : count = der.MAX_ELEMENTS
    · have hmv : l.length = maxElements := by rw [← hc, hm, max_elements]
      have hz : manyOf p 0 (left r) = .error (.der .tooManyElements) := by
        cases hlr : left r with
        | nil => exact absurd hlr hnil
        | cons b s => rfl
      simp only [hm, ite_true, WP.spec_ok]
      rw [hmany, hmv, Nat.sub_self, hz]
      simp [Listed, cert_bind_err, errE, err]
    simp only [hm, ite_false]
    have hlt : l.length < maxElements := by
      have : count.val ≠ maxElements := fun h => hm (UScalar.eq_of_val_eq (by rw [h, max_elements]))
      omega
    have hsplit : manyOf p (maxElements - l.length) (left r) = (p (left r) >>= fun x =>
        manyOf p (maxElements - l.length - 1) x.2 >>= fun y => .ok (x.1 :: y.1, y.2)) := by
      conv => lhs; rw [show maxElements - l.length = (maxElements - l.length - 1) + 1 by omega]
      exact manyOf_cons p _ hnil
    refine WP.spec_bind (hstep r count l s hb hc hlt ht hi) ?_
    rintro ⟨x, r2, s2⟩ h
    rcases match_cases h with ⟨u, ⟨b, rest⟩, hx, hs, hb2, hlr, hi2⟩ | ⟨e, hx, hs⟩
    · simp only at hx hb2 hlr hi2
      subst hx
      accepted
      have hadd : count.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have := usize_max_pos
        simp only [maxElements] at hlt
        have : (1#usize : Std.Usize).val = 1 := rfl
        omega
      step as ⟨c1, hc1⟩
      refine ⟨⟨l ++ [b], hb2, by simp [hc1, hc], by simp; omega, ?_, hi2⟩, by
        simp only [hc1, hc]; omega⟩
      rw [hlr]
      exact ht.snoc hnil hs
    · simp only at hx
      subst hx
      refused
      rw [hmany, hsplit, hs]
      simp [Listed, cert_bind_err]
  · exact ⟨[], inBounds_new _, rfl, by simp, by rw [left_new]; exact .nil _, h0⟩

/-! ## The elements of a list that decoded -/

/-- The octets `s` are the encodings of `ts`, one after another. -/
abbrev Elems (s : Bytes) (ts : List X509.Spec.Der.Tlv) : Prop :=
  Taken (fun i => liftDer (readTlv i)) ts s []

theorem elems_nil {ts : List X509.Spec.Der.Tlv} (h : Elems [] ts) : ts = [] := by
  cases h with
  | nil => rfl
  | cons hs _ _ => exact absurd rfl hs

theorem elems_cons {s : Bytes} {ts : List X509.Spec.Der.Tlv} (h : Elems s ts) (hs : s ≠ []) :
    ∃ t ts' r, ts = t :: ts' ∧ readTlv s = .ok (t, r) ∧ Elems r ts' := by
  cases h with
  | nil => exact absurd rfl hs
  | cons _ h t =>
    rename_i b l m
    cases hr : readTlv s with
    | error e => simp only [hr] at h; cases h
    | ok x => simp only [hr] at h; cases h; exact ⟨_, _, _, rfl, rfl, t⟩

theorem Elems.flat : ∀ {ts : List X509.Spec.Der.Tlv} {s : Bytes}, Elems s ts →
    s = (ts.map (·.encoding)).flatten
  | [], s, h => by cases h; rfl
  | t :: ts, s, h => by
    have hne : s ≠ [] := by
      intro h0; rw [h0] at h; have := elems_nil h; cases this
    obtain ⟨t', ts', r, h1, h2, h3⟩ := elems_cons h hne
    cases h1
    rw [List.map_cons, List.flatten_cons, ← Elems.flat h3]
    exact (readTlv_prefix _ _ _ h2).1

/-- `p` reads one element, and reads the same from that element's encoding alone. -/
def Single {β : Type} (p : Parser β) : Prop :=
  ∀ s b r, p s = .ok (b, r) → ∃ t, readTlv s = .ok (t, r) ∧ p t.encoding = .ok (b, [])

/-! ## What a parser accepted -/

theorem bind_ok_inv {α β : Type} {x : Except X509.Spec.Error α} {f : α → Except X509.Spec.Error β}
    {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem liftDer_inv {α : Type} {x : Except X509.Spec.Der.Error α} {a : α}
    (h : liftDer x = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

theorem element_inv {T : X509.Spec.Der.Tag} {s : Bytes} {x : X509.Spec.Der.Tlv × Bytes}
    (h : element T s = .ok x) : readTlv s = .ok x ∧ x.1.tag = T := by
  rw [element_eq] at h
  obtain ⟨a, h1, h2⟩ := bind_ok_inv h
  split at h2
  · cases h2
  · rename_i ht; cases h2; exact ⟨liftDer_inv h1, not_not.mp ht⟩

theorem element_of {T : X509.Spec.Der.Tag} {s : Bytes} {x : X509.Spec.Der.Tlv × Bytes}
    (h : readTlv s = .ok x) (ht : x.1.tag = T) : element T s = .ok x := by
  rw [element_eq, h, liftDer_ok, cert_bind_ok]; simp [ht]

theorem parseAll_inv {α : Type} {p : Parser α} {s : Bytes} {a : α} (h : parseAll p s = .ok a) :
    p s = .ok (a, []) := by
  rw [parseAll_eq] at h
  obtain ⟨⟨b, r⟩, h1, h2⟩ := bind_ok_inv h
  simp only at h2
  split at h2
  · rename_i hr; cases h2; rw [h1, hr]
  · cases h2

theorem oid_inv {s : Bytes} {x : List Nat × Bytes} (h : oid s = .ok x) :
    ∃ t, readTlv s = .ok (t, x.2) ∧ t.tag = tagOid ∧ decodeOid t.contents = .ok x.1 := by
  unfold oid at h
  rw [parser_bind] at h
  obtain ⟨⟨t, r⟩, h1, h2⟩ := bind_ok_inv h
  obtain ⟨h3, h4⟩ := element_inv h1
  obtain ⟨a, h5, h6⟩ := bind_ok_inv h2
  cases h6
  exact ⟨t, h3, h4, liftDer_inv h5⟩

/-- A parser that reads one element of tag `T` and decodes what it holds with `q`. -/
def OneElement {β : Type} (T : X509.Spec.Der.Tag) (q : X509.Spec.Der.Tlv → Except X509.Spec.Error β)
    (p : Parser β) : Prop :=
  ∀ s, p s = (element T s >>= fun x => q x.1 >>= fun b => .ok (b, x.2))

theorem OneElement.inv {β : Type} {T : X509.Spec.Der.Tag}
    {q : X509.Spec.Der.Tlv → Except X509.Spec.Error β} {p : Parser β} (h : OneElement T q p)
    {s : Bytes} {x : β × Bytes} (hx : p s = .ok x) :
    ∃ t, readTlv s = .ok (t, x.2) ∧ t.tag = T ∧ q t = .ok x.1 := by
  rw [h s] at hx
  obtain ⟨⟨t, r⟩, h1, h2⟩ := bind_ok_inv hx
  obtain ⟨b, h3, h4⟩ := bind_ok_inv h2
  obtain ⟨h5, h6⟩ := element_inv h1
  cases h4
  exact ⟨t, h5, h6, h3⟩

theorem OneElement.single {β : Type} {T : X509.Spec.Der.Tag}
    {q : X509.Spec.Der.Tlv → Except X509.Spec.Error β} {p : Parser β} (h : OneElement T q p) :
    Single p := by
  intro s b r hx
  obtain ⟨t, h1, h2, h3⟩ := h.inv hx
  refine ⟨t, h1, ?_⟩
  rw [h, element_of (readTlv_self h1) h2, cert_bind_ok, h3, cert_bind_ok]

/-- What an element holds, from the encoding it was kept with. -/
theorem OneElement.whole {β : Type} {T : X509.Spec.Der.Tag}
    {q : X509.Spec.Der.Tlv → Except X509.Spec.Error β} {p : Parser β} (h : OneElement T q p)
    {e : reader.Element} (hw : Whole e) {b : β} {r : Bytes}
    (hx : p (bytes e.encoding.val) = .ok (b, r)) : tag e.tag = T ∧ q (elt e) = .ok b := by
  obtain ⟨t, h1, h2, h3⟩ := h.inv hx
  rw [hw] at h1
  cases h1
  exact ⟨h2, h3⟩

/-- The components of a list that decoded are its elements, each decoded. -/
theorem Taken.elems {β : Type} {p : Parser β} (hp : Single p) {l : List β} {s : Bytes}
    (h : Taken p l s []) : ∃ ts, Elems s ts ∧
      List.Forall₂ (fun t b => p t.encoding = .ok (b, [])) ts l := by
  generalize hr : ([] : Bytes) = r at h
  induction h with
  | nil s => subst hr; exact ⟨[], .nil _, .nil⟩
  | cons hs h _ ih =>
    obtain ⟨ts, h1, h2⟩ := ih hr
    obtain ⟨t, ht, he⟩ := hp _ _ _ h
    subst hr
    exact ⟨t :: ts, .cons hs (by simp only [ht]; rfl) h1, .cons he h2⟩

/-- The same for a parser of one element, with what each element holds. -/
theorem Taken.parts {β : Type} {T : X509.Spec.Der.Tag}
    {q : X509.Spec.Der.Tlv → Except X509.Spec.Error β} {p : Parser β} (hp : OneElement T q p)
    {l : List β} {s : Bytes} (h : Taken p l s []) : ∃ ts, Elems s ts ∧
      List.Forall₂ (fun t b => t.tag = T ∧ q t = .ok b) ts l := by
  generalize hr : ([] : Bytes) = r at h
  induction h with
  | nil s => subst hr; exact ⟨[], .nil _, .nil⟩
  | cons hs h _ ih =>
    obtain ⟨ts, h1, h2⟩ := ih hr
    obtain ⟨t, ht, he⟩ := hp.inv h
    subst hr
    exact ⟨t :: ts, .cons hs (by simp only [ht]; rfl) h1, .cons he h2⟩

theorem elements_of (contents : Slice Std.U8) :
    reader.Elements.of contents = ok { input := contents, pos := 0#usize } := by
  unfold reader.Elements.of; rw [new_spec, bind_ok]

/-- The next element of a list that decoded. -/
theorem elements_read_spec {r : reader.Reader} (h : InBounds r) {ts : List X509.Spec.Der.Tlv}
    (ht : Elems (left r) ts) :
    reader.Elements.read r ⦃ x => match ts with
      | [] => x.1 = none
      | t :: ts' => ∃ e, x.1 = some e ∧ elt e = t ∧ Whole e ∧ InBounds x.2 ∧ Elems (left x.2) ts' ⦄ := by
  unfold reader.Elements.read
  rw [is_empty_spec h, bind_ok]
  by_cases hnil : left r = []
  · rw [hnil] at ht
    obtain rfl := elems_nil ht
    simp [hnil]
  obtain ⟨t, ts', rest, rfl, hr, hts⟩ := elems_cons ht hnil
  simp only [hnil, decide_false, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (any_spec h) ?_
  rintro ⟨x, r2⟩ hx
  rw [hr, liftDer_ok] at hx
  rcases reads_cases hx with ⟨e, b, rfl, hs, ⟨hbe, hw⟩, hb⟩ | ⟨e, rfl, hs⟩
  · cases hs
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.is_ok, core.result.Result.ok,
      massert, bind_ok, WP.spec_ok, ite_true]
    exact ⟨e, rfl, hbe.symm, hw, hb, hts⟩
  · cases hs

/-- Fewer octets are left after an element is read. -/
theorem elems_shrink {s r : Bytes} {t : X509.Spec.Der.Tlv} {ts : List X509.Spec.Der.Tlv}
    (h : Elems s (t :: ts)) (hr : Elems r ts) : r.length < s.length := by
  have hne : s ≠ [] := by
    intro h0; rw [h0] at h; have := elems_nil h; cases this
  obtain ⟨t', ts', rest, h1, h2, h3⟩ := elems_cons h hne
  cases h1
  rw [hr.flat, ← h3.flat]
  exact readTlv_len _ _ _ h2

/-- The loop over a list that decoded, each step keeping `Inv` of the elements before it or
refusing with `Bad`. -/
theorem each_element_spec {S T : Type} (inst : scan.ElementStep T S) (contents : Slice Std.U8)
    (comp : T) (st : S) {ts : List X509.Spec.Der.Tlv} (ht : Elems (bytes contents.val) ts)
    (Inv : List X509.Spec.Der.Tlv → S → Prop) (Bad : error.Error → S → Prop) (h0 : Inv [] st)
    (hstep : ∀ pre e post s, ts = pre ++ elt e :: post → Whole e → Inv pre s →
      inst.element comp e s ⦃ x => match x.1 with
        | .Ok _ => Inv (pre ++ [elt e]) x.2
        | .Err er => Bad er x.2 ⦄) :
    scan.each_element inst contents comp st ⦃ x => match x.1 with
      | .Ok _ => Inv ts x.2
      | .Err er => Bad er x.2 ⦄ := by
  unfold scan.each_element
  rw [elements_of, bind_ok]
  unfold scan.each_element_loop
  apply loop.spec_decr_nat (fun (s : S × reader.Elements) => (left s.2).length)
    (fun s => ∃ pre post, ts = pre ++ post ∧ InBounds s.2 ∧ Elems (left s.2) post ∧ Inv pre s.1)
  · rintro ⟨s, r⟩ ⟨pre, post, hts, hb, hel, hi⟩
    simp only at hb hel hi ⊢
    unfold scan.each_element_loop.body
    refine WP.spec_bind (elements_read_spec hb hel) ?_
    rintro ⟨o, r2⟩ ho
    cases post with
    | nil =>
      simp only at ho
      subst ho
      simp only [Aeneas.Std.uncurry_apply_pair, WP.spec_ok]
      rw [hts, List.append_nil]; exact hi
    | cons t post =>
      obtain ⟨e, ho, rfl, hw, hb2, hel2⟩ := ho
      simp only at ho hb2 hel2
      subst ho
      simp only [Aeneas.Std.uncurry_apply_pair]
      refine WP.spec_bind (hstep pre e post s hts hw hi) ?_
      rintro ⟨x, s2⟩ hx
      rcases x with u | er
      · accepted
        simp only [WP.spec_ok] at hx ⊢
        refine ⟨⟨pre ++ [elt e], post, by simp [hts], hb2, hel2, hx⟩, ?_⟩
        exact elems_shrink hel hel2
      · simp only at hx
        refused
        exact hx
  · exact ⟨[], ts, rfl, inBounds_new _, by rw [left_new]; exact ht, h0⟩

/-- Whether a test that answers for every element of the list holds for one. -/
theorem any_element_spec {T : Type} (inst : scan.ElementTest T) (contents : Slice Std.U8)
    (test : T) {ts : List X509.Spec.Der.Tlv} (ht : Elems (bytes contents.val) ts)
    (f : X509.Spec.Der.Tlv → Bool)
    (hstep : ∀ e, elt e ∈ ts → Whole e → inst.holds test e ⦃ x => x = .Ok (f (elt e)) ⦄) :
    scan.any_element inst contents test ⦃ x => x = .Ok (ts.any f) ⦄ := by
  unfold scan.any_element
  rw [elements_of, bind_ok]
  unfold scan.any_element_loop
  apply loop.spec_decr_nat (fun (r : reader.Elements) => (left r).length)
    (fun r => ∃ post, (∀ t ∈ post, t ∈ ts) ∧ InBounds r ∧ Elems (left r) post ∧
      ts.any f = post.any f)
  · rintro r ⟨post, hts, hb, hel, hi⟩
    unfold scan.any_element_loop.body
    refine WP.spec_bind (elements_read_spec hb hel) ?_
    rintro ⟨o, r2⟩ ho
    cases post with
    | nil =>
      simp only at ho
      subst ho
      simp only [Aeneas.Std.uncurry_apply_pair, WP.spec_ok]
      rw [hi]; rfl
    | cons t post =>
      obtain ⟨e, ho, rfl, hw, hb2, hel2⟩ := ho
      simp only at ho hb2 hel2
      subst ho
      simp only [Aeneas.Std.uncurry_apply_pair]
      refine WP.spec_bind (hstep e (hts _ (by simp)) hw) ?_
      rintro x rfl
      accepted
      cases hf : f (elt e) with
      | true => simp [hi, hf]
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨⟨post, fun t h => hts t (by simp [h]), hb2, hel2, by simp [hi, hf]⟩,
          elems_shrink hel hel2⟩
  · exact ⟨ts, fun _ h => h, inBounds_new _, by rw [left_new]; exact ht, rfl⟩

theorem bytes_injective {a b : List Std.U8} (h : bytes a = bytes b) : a = b :=
  List.map_injective_iff.mpr byte_injective h

/-- A computation that meets a specification returns a value. -/
theorem spec_returns {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem slice_ext {α : Type} {a b : Slice α} (h : a.val = b.val) : a = b := Slice.ext _ _ h

/-- Slice equality is equality of octets. -/
theorem slice_eq_spec (a b : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b =
      ok (decide (bytes a.val = bytes b.val)) := by
  have hb : decide (bytes a.val = bytes b.val) = decide (a.val = b.val) := by
    rw [decide_eq_decide]
    exact ⟨bytes_injective, fun h => by rw [h]⟩
  rw [hb]
  obtain ⟨x, hx, hp⟩ := spec_returns (core.slice.cmp.PartialEqSlice.eq_homo_spec
    core.cmp.PartialEqU8 a b (by intro x y; simp [liftFun2]))
  rw [hx]
  congr 1
  have : a = b ↔ a.val = b.val := ⟨fun h => by rw [h], slice_ext⟩
  rw [this] at hp
  cases x <;> simp_all

theorem slice_ne_spec (a b : Slice Std.U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b =
      ok (!decide (bytes a.val = bytes b.val)) := by
  change core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = _
  unfold core.cmp.PartialEq.ne.trait_default
  change (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b >>= _) = _
  rw [slice_eq_spec]
  simp

/-- Whether an element of the list has the contents octets `value`. -/
theorem holds_contents_spec (contents value : Slice Std.U8) {ts : List X509.Spec.Der.Tlv}
    (ht : Elems (bytes contents.val) ts) :
    scan.holds_contents contents value ⦃ b =>
      b = ts.any fun t => decide (t.contents = bytes value.val) ⦄ := by
  unfold scan.holds_contents
  rw [elements_of, bind_ok]
  unfold scan.holds_contents_loop
  generalize hf : (fun t : X509.Spec.Der.Tlv => decide (t.contents = bytes value.val)) = f
  apply loop.spec_decr_nat (fun (r : reader.Elements) => (left r).length)
    (fun r => ∃ post, InBounds r ∧ Elems (left r) post ∧ ts.any f = post.any f)
  · rintro r ⟨post, hb, hel, hi⟩
    unfold scan.holds_contents_loop.body
    refine WP.spec_bind (elements_read_spec hb hel) ?_
    rintro ⟨o, r2⟩ ho
    cases post with
    | nil =>
      simp only at ho
      subst ho
      simp only [Aeneas.Std.uncurry_apply_pair, WP.spec_ok]
      rw [hi]; rfl
    | cons t post =>
      obtain ⟨e, ho, rfl, hw, hb2, hel2⟩ := ho
      simp only at ho hb2 hel2
      subst ho
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [slice_eq_spec, bind_ok]
      have hfe : decide (bytes e.contents.val = bytes value.val) = f (elt e) := by rw [← hf]; rfl
      rw [hfe]
      cases hf : f (elt e) with
      | true => simp [hi, hf]
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨⟨post, hb2, hel2, by simp [hi, hf]⟩, elems_shrink hel hel2⟩
  · exact ⟨ts, inBounds_new _, by rw [left_new]; exact ht, rfl⟩

/-! ## Loops over indices -/

theorem usize_succ {i n : Std.Usize} (h : i.val < n.val) :
    i + 1#usize ⦃ j => j.val = i.val + 1 ⦄ := by
  have : n.val ≤ Usize.max := by scalar_tac
  step as ⟨j, hj⟩
  simp [hj]

/-- The lowest index below `count` where the test holds. -/
theorem position_spec {T : Type} (inst : scan.Test T) (test : T) (count : Std.Usize)
    (f : Nat → Bool)
    (hstep : ∀ i : Std.Usize, i.val < count.val → inst.«at» test i ⦃ b => b = f i.val ⦄) :
    scan.position inst test count ⦃ o => match o with
      | some k => k.val < count.val ∧ f k.val = true ∧ ∀ j < k.val, f j = false
      | none => ∀ j < count.val, f j = false ⦄ := by
  unfold scan.position scan.position_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => count.val - i.val)
    (fun i => i.val ≤ count.val ∧ ∀ j < i.val, f j = false)
  · rintro i ⟨hi, hj⟩
    unfold scan.position_loop.body
    by_cases hlt : i.val < count.val
    · rw [ite_eq_left (by scalar_tac)]
      refine WP.spec_bind (hstep i hlt) ?_
      rintro b rfl
      cases hf : f i.val with
      | true => simpa [hlt, hf] using hj
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine WP.spec_bind (usize_succ hlt) ?_
        intro i1 h1
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, fun j h => ?_⟩, by omega⟩
        by_cases he : j = i.val
        · rw [he, hf]
        · exact hj j (by omega)
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      intro j h
      exact hj j (by omega)
  · simp

/-- How many indices below `count` the test holds at. -/
theorem count_spec {T : Type} (inst : scan.Test T) (test : T) (count : Std.Usize)
    (f : Nat → Bool)
    (hstep : ∀ i : Std.Usize, i.val < count.val → inst.«at» test i ⦃ b => b = f i.val ⦄) :
    scan.count inst test count ⦃ n => n.val = (List.range count.val).countP f ⦄ := by
  unfold scan.count scan.count_loop
  apply loop.spec_decr_nat (fun (s : Std.Usize × Std.Usize) => count.val - s.2.val)
    (fun s => s.2.val ≤ count.val ∧ s.1.val = (List.range s.2.val).countP f)
  · rintro ⟨n, i⟩ ⟨hi, hn⟩
    simp only at hi hn ⊢
    unfold scan.count_loop.body
    by_cases hlt : i.val < count.val
    · rw [ite_eq_left (by scalar_tac)]
      refine WP.spec_bind (hstep i hlt) ?_
      rintro b rfl
      have hle : n.val ≤ i.val := by
        rw [hn]; exact le_trans List.countP_le_length (by simp)
      refine WP.spec_bind (Pₘ := fun n1 => n1.val = n.val + if f i.val then 1 else 0) ?_ ?_
      · cases hf : f i.val with
        | true =>
          simp only [ite_true]
          exact usize_succ (n := count) (by omega)
        | false => simp
      intro n1 h1
      refine WP.spec_bind (usize_succ hlt) ?_
      intro i1 h2
      simp only [WP.spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [h2, h1, hn, List.range_succ, List.countP_append]
      simp [List.countP_cons]
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      rw [hn, show i.val = count.val by omega]
  · simp

/-- The loop over the indices from `a` to below `count`, each step keeping `Inv` or refusing with
`Bad`. -/
theorem each_spec {S T : Type} (inst : scan.Step T S) (comp : T) (a count : Std.Usize) (st : S)
    (ha : a.val ≤ count.val) (Inv : Nat → S → Prop) (Bad : error.Error → S → Prop)
    (h0 : Inv a.val st)
    (hstep : ∀ (i : Std.Usize) (s : S), a.val ≤ i.val → i.val < count.val → Inv i.val s →
      inst.«at» comp i s ⦃ x => match x.1 with
        | .Ok _ => Inv (i.val + 1) x.2
        | .Err er => Bad er x.2 ⦄) :
    scan.each inst comp a count st ⦃ x => match x.1 with
      | .Ok _ => Inv count.val x.2
      | .Err er => Bad er x.2 ⦄ := by
  unfold scan.each scan.each_loop
  apply loop.spec_decr_nat (fun (s : S × Std.Usize) => count.val - s.2.val)
    (fun s => a.val ≤ s.2.val ∧ s.2.val ≤ count.val ∧ Inv s.2.val s.1)
  · rintro ⟨s, i⟩ ⟨hai, hi, hinv⟩
    simp only at hai hi hinv ⊢
    unfold scan.each_loop.body
    by_cases hlt : i.val < count.val
    · rw [ite_eq_left (by scalar_tac)]
      refine WP.spec_bind (hstep i s hai hlt hinv) ?_
      rintro ⟨x, s2⟩ hx
      rcases x with u | er
      · accepted
        refine WP.spec_bind (usize_succ hlt) ?_
        intro i1 h1
        simp only [WP.spec_ok] at hx ⊢
        exact ⟨⟨by omega, by omega, by rw [h1]; exact hx⟩, by omega⟩
      · simp only at hx
        refused
        exact hx
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      rw [← show i.val = count.val by omega]; exact hinv
  · exact ⟨le_refl _, ha, h0⟩

end X509Verify
