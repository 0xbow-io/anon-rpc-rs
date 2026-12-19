import X509Verify.Proofs.Fields

/-!
# The extensions of a certificate (RFC 5280 §4.2)

`cert::extensions` refuses a list that names an extension twice. It remembers the first 16
identifiers and reads the list again for the rest, and the theorems here prove that the two
together find every duplicate.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

def extOf (e : cert.Extension) : Extension := ⟨arcs e.id, e.critical, bytes e.value.val⟩

/-- An extension that decoded. -/
def ExtOk (e : cert.Extension) : Prop := decodeOid (bytes e.id.val) = .ok (arcs e.id)

/-- What an extension's element holds. -/
def extIn (t : X509.Spec.Der.Tlv) : Except X509.Spec.Error Extension :=
  parseAll (do
    let id ← oid
    let critical ← match ← optionalElement tagBoolean with
      | none => pure false
      | some b => do
        let v ← liftDer (decodeBoolean b.contents)
        if !v then throw (.der .explicitDefault)
        pure true
    let value ← element tagOctetString
    pure ⟨id, critical, value.contents⟩) t.contents

theorem extension_one : OneElement tagSequence extIn extension := by
  intro s
  unfold extension extIn
  rw [parser_bind]
  rfl

theorem extension_spec {r : reader.Reader} (h : InBounds r) :
    cert.extension r ⦃ x =>
      Reads (fun a b => b = extOf a ∧ ExtOk a) x (extension (left r)) ⦄ := by
  unfold cert.extension extension
  tags
  accepted
  reads (element_spec h der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  reads (oid_spec (inBounds_new e.contents)) with o b r2 hs2 hr2 hb2
  obtain ⟨rfl, ho⟩ := hr2
  reads (optional_spec hb2 (utag 1#u32) (T := tagBoolean) rfl) with p q r3 hs3 hr3 hb3
  obtain ⟨rfl, hp⟩ := hr3
  cases p with
  | none =>
    simp only [Option.map_none]
    accepted
    reads (element_spec hb3 (utag 4#u32) (T := tagOctetString) rfl) with v w r4 hs4 hr4 hb4
    obtain ⟨⟨rfl, hvw⟩, _⟩ := hr4
    finishes hb4
    simp only [WP.spec_ok, Reads, match_ok_ok]
    exact ⟨⟨rfl, ho⟩, hb1, trivial⟩
  | some p =>
    simp only [Option.map_some]
    accepted
    agrees (decode_boolean_spec p.contents) with u v hs4 hr4
    subst hr4
    cases u with
    | false => simp [Reads, cert_throw_eq, cert_bind_err, errE, err]
    | true =>
      try simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      try accepted
      reads (element_spec hb3 (utag 4#u32) (T := tagOctetString) rfl) with v w r4 hs5 hr5 hb4
      obtain ⟨⟨rfl, hvw⟩, _⟩ := hr5
      finishes hb4
      simp only [WP.spec_ok, Reads, match_ok_ok]
      exact ⟨⟨rfl, ho⟩, hb1, trivial⟩

/-! ## Reading a decoded list again -/

/-- Reading the next element where the specification's parser read one. -/
theorem elements_next {r : reader.Reader} (h : InBounds r) {t : X509.Spec.Der.Tlv} {rest : Bytes}
    (hne : left r ≠ []) (ht : readTlv (left r) = .ok (t, rest)) :
    reader.Elements.read r ⦃ x => ∃ e, x.1 = some e ∧ elt e = t ∧ Whole e ∧ InBounds x.2 ∧
      left x.2 = rest ⦄ := by
  unfold reader.Elements.read
  rw [is_empty_spec h, bind_ok]
  simp only [hne, decide_false, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (any_spec h) ?_
  rintro ⟨x, r2⟩ hx
  rw [ht, liftDer_ok] at hx
  rcases reads_cases hx with ⟨e, b, rfl, hs, ⟨hbe, hw⟩, hb⟩ | ⟨e, rfl, hs⟩
  · cases hs
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.is_ok, core.result.Result.ok,
      massert, bind_ok, WP.spec_ok, ite_true]
    exact ⟨e, rfl, hbe.symm, hw, hb, trivial⟩
  · cases hs

theorem extIn_oid {t : X509.Spec.Der.Tlv} {b : Extension} (h : extIn t = .ok b) :
    ∃ u r, readTlv t.contents = .ok (u, r) ∧ u.tag = tagOid ∧ decodeOid u.contents = .ok b.id := by
  have h1 := parseAll_inv h
  rw [parser_bind] at h1
  obtain ⟨⟨i, m⟩, h2, h3⟩ := bind_ok_inv h1
  obtain ⟨u, h4, h5, h6⟩ := oid_inv h2
  rw [parser_bind] at h3
  obtain ⟨⟨c, m'⟩, h7, h8⟩ := bind_ok_inv h3
  refine ⟨u, m, h4, h5, ?_⟩
  suffices hb : b.id = i by rw [hb]; exact h6
  cases c with
  | none =>
    simp only [parser_bind, parser_pure, cert_bind_ok] at h8
    obtain ⟨_, _, h10⟩ := bind_ok_inv h8
    simp only [Except.ok.injEq, Prod.mk.injEq] at h10
    rw [← h10.1]
  | some c =>
    simp only [parser_bind, parser_monadLift] at h8
    obtain ⟨⟨v, m2⟩, _, h10⟩ := bind_ok_inv h8
    cases v with
    | false => simp [parser_bind, parser_throw, cert_bind_err] at h10
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, parser_bind, parser_pure,
        cert_bind_ok] at h10
      obtain ⟨_, _, h12⟩ := bind_ok_inv h10
      simp only [Except.ok.injEq, Prod.mk.injEq] at h12
      rw [← h12.1]

theorem readTlv_ne_nil {s : Bytes} {x : X509.Spec.Der.Tlv × Bytes} (h : readTlv s = .ok x) :
    s ≠ [] := by
  rintro rfl; cases h

theorem has_id_spec (contents id : Slice Std.U8) {t : X509.Spec.Der.Tlv} {b : Extension}
    (hc : bytes contents.val = t.contents) (h : extIn t = .ok b) {i : List Nat}
    (hi : decodeOid (bytes id.val) = .ok i) :
    cert.has_id contents id ⦃ x => x = decide (b.id = i) ⦄ := by
  obtain ⟨u, r, h1, h2, h3⟩ := extIn_oid h
  unfold cert.has_id
  rw [elements_of, bind_ok]
  refine WP.spec_bind (elements_next (inBounds_new _) (t := u) (rest := r)
    (by rw [left_new, hc]; exact readTlv_ne_nil h1) (by rw [left_new, hc]; exact h1)) ?_
  rintro ⟨o, r2⟩ ⟨e, ho, rfl, -⟩
  simp only at ho
  subst ho
  simp only [Aeneas.Std.uncurry_apply_pair, slice_eq_spec, WP.spec_ok, decide_eq_decide]
  exact decodeOid_eq_iff h3 hi

/-- Whether one of the first `count` extensions has the identifier. -/
theorem repeated_spec (contents : Slice Std.U8) (count : Std.Usize) (id : Slice Std.U8)
    {l : List Extension} {r : Bytes} (ht : Taken extension l (bytes contents.val) r)
    (hc : count.val = l.length) {i : List Nat} (hi : decodeOid (bytes id.val) = .ok i) :
    cert.repeated contents count id ⦃ x => x = l.any fun b => decide (b.id = i) ⦄ := by
  unfold cert.repeated
  rw [elements_of, bind_ok]
  unfold cert.repeated_loop
  apply loop.spec_decr_nat (fun (s : reader.Elements × Std.Usize) => count.val - s.2.val)
    (fun s => ∃ post, InBounds s.1 ∧ Taken extension post (left s.1) r ∧
      s.2.val + post.length = count.val ∧
      (l.any fun b => decide (b.id = i)) = post.any fun b => decide (b.id = i))
  · rintro ⟨q, k⟩ ⟨post, hb, hp, hk, ha⟩
    simp only at hb hp hk
    unfold cert.repeated_loop.body
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases hp with
    | nil =>
      rw [ite_eq_right (by simp at hk; scalar_tac)]
      simp only [WP.spec_ok]
      rw [ha]; rfl
    | @cons b post _ m _ hne hx hp =>
      have hlt : k.val < count.val := by simp at hk; omega
      rw [ite_eq_left (by scalar_tac)]
      obtain ⟨t, h1, h2, h3⟩ := extension_one.inv hx
      refine WP.spec_bind (elements_next hb hne h1) ?_
      rintro ⟨o, q2⟩ ⟨e, ho, rfl, hw, hb2, hl2⟩
      simp only at ho hb2 hl2
      subst ho
      simp only [Aeneas.Std.uncurry_apply_pair]
      refine WP.spec_bind (has_id_spec e.contents id rfl h3 hi) ?_
      rintro y rfl
      by_cases hbi : b.id = i
      · simp [ha, hbi]
      · simp only [hbi, decide_false, Bool.false_eq_true, ite_false]
        refine WP.spec_bind (usize_succ hlt) ?_
        intro k1 hk1
        simp only [WP.spec_ok]
        refine ⟨⟨post, hb2, by rw [hl2]; exact hp, by simp at hk; omega, ?_⟩, by omega⟩
        rw [ha]; simp [hbi]
  · exact ⟨l, inBounds_new _, by rw [left_new]; exact ht, by simpa using hc.symm, rfl⟩

/-! ## Duplicates -/

/-- `seen` holds the identifiers of the first 16 extensions of `l`. -/
structure Remembers (seen : cert.Seen) (l : List Extension) : Prop where
  len : seen.len.val = min l.length 16
  ids : ∀ j, j < seen.len.val → ∀ s, seen.ids.val[j]? = some s →
    ∃ b, l[j]? = some b ∧ decodeOid (bytes s.val) = .ok b.id

theorem remembered_ids : cert.REMEMBERED_IDS = 16#usize := by simp [cert.REMEMBERED_IDS]

theorem contains_spec {seen : cert.Seen} {l : List Extension} (h : Remembers seen l)
    (id : Slice Std.U8) {i : List Nat} (hi : decodeOid (bytes id.val) = .ok i) :
    cert.Seen.contains seen id ⦃ x => x = (l.take 16).any fun b => decide (b.id = i) ⦄ := by
  unfold cert.Seen.contains
  simp only [lift, bind_ok]
  have hlen : seen.ids.val.length = 16 := by simp
  have hl16 : seen.len.val ≤ 16 := by rw [h.len]; omega
  refine WP.spec_bind (position_spec _ _ _ (fun j => ((l.take 16)[j]?).any fun b => decide (b.id = i))
    ?_) ?_
  · intro j hj
    change cert.KeptId.Insts.X509_verifyScanTest.at _ j ⦃ _ ⦄
    unfold cert.KeptId.Insts.X509_verifyScanTest.at
    have hj2 : j.val < seen.ids.val.length := by omega
    refine WP.spec_bind (Slice.index_usize_spec _ j (by simpa [Array.to_slice] using hj2)) ?_
    intro s hs
    simp only [Array.to_slice] at hs
    obtain ⟨b, hb, hd⟩ := h.ids j.val hj s (by rw [List.getElem?_eq_getElem hj2, hs]; simp)
    have hb2 : (l.take 16)[j.val]? = some b := by
      rw [List.getElem?_take_of_lt (by omega)]; exact hb
    simp only [slice_eq_spec, WP.spec_ok, hb2, Option.any_some, decide_eq_decide]
    exact decodeOid_eq_iff hd hi
  · intro o ho
    simp only [WP.spec_ok]
    have hlen2 : seen.len.val = (l.take 16).length := by rw [h.len, List.length_take]; omega
    cases o with
    | some k =>
      simp only [core.option.Option.is_some]
      obtain ⟨h1, h2, _⟩ := ho
      refine Eq.symm ?_
      change _ = true
      rw [List.any_eq_true]
      have hk : k.val < (l.take 16).length := by omega
      rw [List.getElem?_eq_getElem hk] at h2
      exact ⟨_, List.getElem_mem hk, by simpa using h2⟩
    | none =>
      simp only [core.option.Option.is_some]
      refine Eq.symm ?_
      change _ = false
      rw [List.any_eq_false]
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      have := ho j (by omega)
      rw [List.getElem?_eq_getElem hj] at this
      simpa using this

theorem keep_spec {seen : cert.Seen} {l : List Extension} (h : Remembers seen l)
    (id : Slice Std.U8) {b : Extension} (hi : decodeOid (bytes id.val) = .ok b.id) :
    cert.Seen.keep seen id ⦃ x => Remembers x (l ++ [b]) ⦄ := by
  unfold cert.Seen.keep
  rw [remembered_ids]
  have hlen : seen.ids.val.length = 16 := by simp
  by_cases hlt : seen.len.val < 16
  · rw [ite_eq_left (by scalar_tac)]
    have hl : seen.len.val = l.length := by have := h.len; omega
    refine WP.spec_bind (Array.update_spec seen.ids seen.len id (by simpa using hlt)) ?_
    intro a ha
    refine WP.spec_bind (usize_succ (n := 16#usize) (by simpa using hlt)) ?_
    intro k hk
    simp only [WP.spec_ok]
    constructor
    · simp only [hk, hl, List.length_append, List.length_singleton]; omega
    · intro j hj s hs
      simp only [hk] at hj
      simp only [ha, Array.set_val_eq] at hs
      by_cases he : j = seen.len.val
      · subst he
        rw [List.getElem?_set_self (by omega)] at hs
        cases hs
        exact ⟨b, by rw [hl]; simp, hi⟩
      · rw [List.getElem?_set_ne (by omega)] at hs
        obtain ⟨c, hc, hd⟩ := h.ids j (by omega) s hs
        exact ⟨c, by rw [List.getElem?_append_left (by omega)]; exact hc, hd⟩
  · rw [ite_eq_right (by scalar_tac)]
    simp only [WP.spec_ok]
    have := h.len
    constructor
    · simp only [List.length_append, List.length_singleton]; omega
    · intro j hj s hs
      obtain ⟨c, hc, hd⟩ := h.ids j hj s hs
      exact ⟨c, by rw [List.getElem?_append_left (by omega)]; exact hc, hd⟩

theorem repeats_spec (contents : Slice Std.U8) {seen : cert.Seen} {l : List Extension}
    {r : Bytes} (ht : Taken extension l (bytes contents.val) r) (h : Remembers seen l)
    (count : Std.Usize) (hc : count.val = l.length) (id : Slice Std.U8) {i : List Nat}
    (hi : decodeOid (bytes id.val) = .ok i) :
    cert.ListedExtension.repeats { contents } seen count id ⦃ x =>
      x = l.any fun b => decide (b.id = i) ⦄ := by
  unfold cert.ListedExtension.repeats
  refine WP.spec_bind (contains_spec h id hi) ?_
  rintro x rfl
  have hsplit : (l.any fun b => decide (b.id = i)) =
      ((l.take 16).any (fun b => decide (b.id = i)) || (l.drop 16).any fun b => decide (b.id = i)) := by
    rw [← List.any_append, List.take_append_drop]
  cases hx : (l.take 16).any fun b => decide (b.id = i) with
  | true => simp [hsplit, hx]
  | false =>
    simp only [Bool.false_eq_true, ite_false, remembered_ids]
    by_cases hgt : 16 < l.length
    · rw [ite_eq_left (by scalar_tac)]
      exact repeated_spec contents count id ht hc hi
    · rw [ite_eq_right (by scalar_tac)]
      rw [hsplit, hx, List.drop_eq_nil_of_le (by omega)]
      simp

theorem eraseDups_length : ∀ (n : Nat) (l : List (List Nat)), l.length ≤ n →
    l.eraseDups.length ≤ l.length ∧ (l.eraseDups.length = l.length ↔ l.Nodup)
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons]
    have hf := List.length_filter_le (fun b => !b == a) l
    obtain ⟨h1, h2⟩ := eraseDups_length n (l.filter fun b => !b == a) (by simp at h; omega)
    simp only [List.length_cons, List.nodup_cons]
    refine ⟨by omega, ?_, ?_⟩
    · intro he
      have hlen : (l.filter fun b => !b == a).length = l.length := by omega
      have hall := List.length_filter_eq_length_iff.mp hlen
      refine ⟨fun hm => by simpa using hall a hm, ?_⟩
      rw [← List.filter_eq_self.mpr hall]
      exact h2.mp (by omega)
    · rintro ⟨hm, hn⟩
      have hself : (l.filter fun b => !b == a) = l := List.filter_eq_self.mpr (by
        intro b hb
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        rintro rfl; exact hm hb)
      rw [hself] at h2 ⊢
      rw [h2.mpr hn]

theorem nodup_snoc (l : List Extension) (b : Extension) : ((l ++ [b]).map (·.id)).Nodup ↔
    (l.map (·.id)).Nodup ∧ (l.any fun c => decide (c.id = b.id)) = false := by
  rw [List.map_append, List.map_singleton, ← List.concat_eq_append, List.nodup_concat, and_comm]
  refine and_congr_right fun _ => ?_
  simp

/-! ## The list -/

/-- The extensions that a list's contents octets hold. -/
def extsOf (e : cert.Extensions) : List Extension := okOr (sequenceOf extension (bytes e.val))

/-- A list of extensions that decoded, each at most once. -/
structure ExtsOk (e : cert.Extensions) : Prop where
  list : sequenceOf extension (bytes e.val) = .ok (extsOf e)
  once : ((extsOf e).map (·.id)).Nodup

theorem extensions_spec {r : reader.Reader} (h : InBounds r) :
    cert.extensions r ⦃ x =>
      Reads (fun a b => b = extsOf a ∧ ExtsOk a) x (extensions (left r)) ⦄ := by
  unfold cert.extensions extensions
  tags
  accepted
  reads (optional_spec h (ctag true 3#u32) (T := ctxC 3) rfl) with p q r1 hs1 hr1 hb1
  obtain ⟨rfl, hp⟩ := hr1
  cases p with
  | none =>
    simp only [Option.map_none, lift, bind_ok]
    have hnil : sequenceOf extension (bytes (Array.to_slice (Std.Array.empty Std.U8)).val) =
        .ok [] := by rw [empty_slice]; rfl
    simp only [WP.spec_ok, Reads, parser_pure, match_ok_ok]
    exact ⟨⟨by rw [extsOf, hnil]; rfl, ⟨by rw [extsOf, hnil]; rfl, by rw [extsOf, hnil]; simp [okOr]⟩⟩,
      hb1, trivial⟩
  | some p =>
    simp only [Option.map_some]
    accepted
    reads (element_spec (inBounds_new p.contents) der.SEQUENCE tag_SEQUENCE) with e s r2 hs2 hr2 hb2
    obtain ⟨⟨rfl, hw⟩, hT⟩ := hr2
    simp only [lift, bind_ok]
    refine WP.spec_bind (components_spec
      cert.ListedExtension.Insts.X509_verifyScanComponentAIdentifiers { contents := e.contents }
      e.contents _ extension (fun l (s : cert.Identifiers) =>
        Remembers s.seen l ∧ s.duplicate = !decide (l.map (·.id)).Nodup) ?_ ?_) ?_
    · exact ⟨⟨by simp, by intro j hj; simp at hj⟩, by simp⟩
    · intro r count l s hb hc hl ht ⟨hi1, hi2⟩
      change cert.ListedExtension.Insts.X509_verifyScanComponentAIdentifiers.read _ r count s ⦃ _ ⦄
      unfold cert.ListedExtension.Insts.X509_verifyScanComponentAIdentifiers.read
      refine WP.spec_bind (extension_spec hb) ?_
      rintro ⟨x, r2⟩ hx
      rcases reads_cases hx with ⟨a, b, rfl, hs, ⟨rfl, hok⟩, hb2⟩ | ⟨e, rfl, hs⟩
      · accepted
        refine WP.spec_bind (repeats_spec e.contents ht hi1 count hc a.id hok) ?_
        rintro y rfl
        rw [hs]
        have hdup : (!decide ((l ++ [extOf a]).map (·.id)).Nodup) =
            (s.duplicate || l.any fun b => decide (b.id = arcs a.id)) := by
          rw [hi2]
          have hn : ((l ++ [extOf a]).map (·.id)).Nodup ↔ (l.map (·.id)).Nodup ∧
              (l.any fun c => decide (c.id = arcs a.id)) = false := nodup_snoc l (extOf a)
          cases h2 : l.any fun b => decide (b.id = arcs a.id) with
          | true =>
            rw [h2] at hn
            have : ¬((l ++ [extOf a]).map (·.id)).Nodup := fun h => by cases (hn.mp h).2
            rw [decide_eq_false this, Bool.or_true]; rfl
          | false =>
            rw [h2] at hn
            by_cases h1 : (l.map (·.id)).Nodup
            · rw [decide_eq_true (hn.mpr ⟨h1, rfl⟩), decide_eq_true h1]; rfl
            · rw [decide_eq_false fun h => h1 (hn.mp h).1, decide_eq_false h1]; rfl
        cases hy : l.any fun b => decide (b.id = arcs a.id) with
        | true =>
          simp only [ite_true]
          refine WP.spec_bind (keep_spec hi1 a.id (b := extOf a) hok) ?_
          intro k hk
          simp only [WP.spec_ok, Component, match_ok_ok]
          exact ⟨hb2, trivial, hk, by rw [hdup, hy]; simp⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          refine WP.spec_bind (keep_spec hi1 a.id (b := extOf a) hok) ?_
          intro k hk
          simp only [WP.spec_ok, Component, match_ok_ok]
          exact ⟨hb2, trivial, hk, by rw [hdup, hy]; simp⟩
      · refused
        rw [hs]
        simp [Component]
    · rintro ⟨x, s⟩ hx
      unfold Listed at hx
      rcases match_cases hx with ⟨n, l, hx, hs, hn, hi1, hi2⟩ | ⟨e, hx, hs⟩
      · simp only at hx hi1 hi2
        subst hx
        simp only [elt_contents, hs]
        accepted
        finishes hb2
        by_cases hl : l = []
        · subst hl
          have : n = 0#usize := UScalar.eq_of_val_eq (by simpa using hn)
          simp [this, Reads, cert_throw_eq, cert_bind_err, errE]
        · have hne : n ≠ 0#usize := by
            intro h0; apply hl; rw [h0] at hn
            exact List.length_eq_zero_iff.mp (by simpa using hn.symm)
          have : l.isEmpty = false := by simpa using hl
          have hd := (eraseDups_length _ (l.map (·.id)) (le_refl _)).2
          simp only [hne, ite_false, this, hi2, Bool.false_eq_true]
          by_cases hnd : (l.map (·.id)).Nodup
          · have hx : extsOf e.contents = l := by rw [extsOf, hs]; rfl
            simp only [hnd, hd.mpr hnd, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
              ne_eq, not_true, WP.spec_ok, Reads, cert_bind_ok, cert_pure_eq, match_ok_ok]
            exact ⟨⟨hx.symm, ⟨by rw [hx]; exact hs, by rw [hx]; exact hnd⟩⟩, hb1, trivial⟩
          · have : (l.map (·.id)).eraseDups.length ≠ (l.map (·.id)).length := fun he => hnd (hd.mp he)
            simp only [hnd, this, decide_false, Bool.not_false, ite_true, ne_eq, not_false_eq_true,
              WP.spec_ok, Reads, cert_throw_eq, cert_bind_err, match_err_err, errE]
      · simp only at hx
        subst hx
        simp only [elt_contents, hs]
        refused

/-! ## Finding an extension -/

theorem tag_boolean_ne_octets : tagBoolean ≠ tagOctetString := by decide

/-- An extension read again from a list that decoded is the one that decoded. -/
theorem checked_extension_spec (contents : Slice Std.U8) {t : X509.Spec.Der.Tlv} {b : Extension}
    (hc : bytes contents.val = t.contents) (h : extIn t = .ok b) :
    cert.checked_extension contents ⦃ x => ∃ a, x = .Ok a ∧ extOf a = b ∧ ExtOk a ⦄ := by
  have h1 := parseAll_inv h
  rw [parser_bind] at h1
  obtain ⟨⟨i, m⟩, h2, h3⟩ := bind_ok_inv h1
  obtain ⟨u, h4, h5, h6⟩ := oid_inv h2
  rw [parser_bind] at h3
  obtain ⟨⟨c, m'⟩, h7, h8⟩ := bind_ok_inv h3
  unfold cert.checked_extension
  tags
  accepted
  refine WP.spec_bind (any_spec (inBounds_new contents)) ?_
  rintro ⟨x, r1⟩ hx
  rw [left_new, hc, h4] at hx
  rcases reads_cases hx with ⟨o, tb, rfl, hs, ⟨rfl, how⟩, hb1⟩ | ⟨e, rfl, hs⟩
  rotate_left
  · cases hs
  simp only [liftDer_ok, Except.ok.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, hm⟩ := hs
  subst hm
  accepted
  have hid : arcs o.contents = i := by
    simp only [elt_contents] at h6; simp [arcs, h6, Except.toOption]
  have hok : decodeOid (bytes o.contents.val) = .ok (arcs o.contents) := by rw [hid]; exact h6
  cases c with
  | none =>
    simp only [parser_bind, parser_pure, cert_bind_ok] at h8
    obtain ⟨⟨v, m2⟩, h9, h10⟩ := bind_ok_inv h8
    obtain ⟨h11, h12⟩ := element_inv h9
    simp only [Except.ok.injEq, Prod.mk.injEq] at h10
    have hm' : m' = left r1 := by
      rw [optionalElement_eq] at h7
      obtain ⟨⟨w, m3⟩, h13, h14⟩ := bind_ok_inv h7
      have : m3 = left r1 := by
        by_cases hn : left r1 = []
        · rw [hn, peekTag_nil] at h13; cases h13; exact hn.symm
        · rw [peekTag_eq _ hn] at h13
          obtain ⟨_, _, h15⟩ := bind_ok_inv h13
          cases h15; rfl
      subst this
      cases w with
      | none => simp only [Except.ok.injEq, Prod.mk.injEq] at h14; exact h14.2.symm
      | some w =>
        simp only at h14
        by_cases hw : w = tagBoolean
        · rw [ite_eq_left hw] at h14
          obtain ⟨_, _, h16⟩ := bind_ok_inv h14
          simp at h16
        · rw [ite_eq_right hw] at h14
          simp only [Except.ok.injEq, Prod.mk.injEq] at h14; exact h14.2.symm
    subst hm'
    refine WP.spec_bind (any_spec hb1) ?_
    rintro ⟨x, r2⟩ hx
    rw [h11] at hx
    rcases reads_cases hx with ⟨p, tb, rfl, hs, ⟨rfl, hpw⟩, hb2⟩ | ⟨e, rfl, hs⟩
    rotate_left
    · cases hs
    simp only [liftDer_ok, Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    accepted
    simp only [elt_tag] at h12
    rw [tag_eq, bind_ok, h12, show tag (utag 1#u32) = tagBoolean from rfl,
      decide_eq_false tag_boolean_ne_octets.symm]
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    refine ⟨_, rfl, ?_, hok⟩
    rw [← h10.1, extOf, hid]; rfl
  | some c =>
    obtain ⟨h13, h14⟩ : readTlv (left r1) = .ok (c, m') ∧ c.tag = tagBoolean := by
      rw [optionalElement_eq] at h7
      obtain ⟨⟨w, m3⟩, h13, h14⟩ := bind_ok_inv h7
      have : m3 = left r1 := by
        by_cases hn : left r1 = []
        · rw [hn, peekTag_nil] at h13; cases h13; exact hn.symm
        · rw [peekTag_eq _ hn] at h13
          obtain ⟨_, _, h15⟩ := bind_ok_inv h13
          cases h15; rfl
      subst this
      cases w with
      | none => simp at h14
      | some w =>
        simp only at h14
        by_cases hw : w = tagBoolean
        · rw [ite_eq_left hw] at h14
          obtain ⟨⟨y1, y2⟩, h15, h16⟩ := bind_ok_inv h14
          cases h16
          exact element_inv h15
        · rw [ite_eq_right hw] at h14
          simp at h14
    simp only [parser_bind, parser_monadLift] at h8
    obtain ⟨⟨v, m2⟩, h9, h10⟩ := bind_ok_inv h8
    obtain ⟨_, _, h9⟩ := bind_ok_inv h9
    cases h9
    cases v with
    | false => simp [parser_bind, parser_throw, cert_bind_err] at h10
    | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, parser_bind, parser_pure,
      cert_bind_ok] at h10
    obtain ⟨⟨v, m3⟩, h15, h16⟩ := bind_ok_inv h10
    obtain ⟨h17, h18⟩ := element_inv h15
    simp only [Except.ok.injEq, Prod.mk.injEq] at h16
    refine WP.spec_bind (any_spec hb1) ?_
    rintro ⟨x, r2⟩ hx
    rw [h13] at hx
    rcases reads_cases hx with ⟨p, tb, rfl, hs, ⟨rfl, hpw⟩, hb2⟩ | ⟨e, rfl, hs⟩
    rotate_left
    · cases hs
    simp only [liftDer_ok, Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, hm⟩ := hs
    subst hm
    accepted
    simp only [elt_tag] at h14
    rw [tag_eq, bind_ok, h14, show tag (utag 1#u32) = tagBoolean from rfl, decide_eq_true rfl]
    simp only [ite_true]
    refine WP.spec_bind (any_spec hb2) ?_
    rintro ⟨x, r3⟩ hx
    rw [h17] at hx
    rcases reads_cases hx with ⟨q, tb, rfl, hs, ⟨rfl, hqw⟩, hb3⟩ | ⟨e, rfl, hs⟩
    rotate_left
    · cases hs
    simp only [liftDer_ok, Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    accepted
    simp only [WP.spec_ok]
    refine ⟨_, rfl, ?_, hok⟩
    rw [← h16.1, extOf, hid]; rfl

theorem ext_elems {e : cert.Extensions} (h : ExtsOk e) : ∃ ts, Elems (bytes e.val) ts ∧
    List.Forall₂ (fun t b => t.tag = tagSequence ∧ extIn t = .ok b) ts (extsOf e) :=
  (sequenceOf_ok h.list).1.parts extension_one

theorem find_nodup {l : List Extension} (h : (l.map (·.id)).Nodup) {b : Extension} (hb : b ∈ l) :
    l.find? (fun x => decide (x.id = b.id)) = some b := by
  induction l with
  | nil => cases hb
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · have : a.id ≠ b.id := fun he => h.1 b hb he.symm
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih h.2 hb

theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) : (∀ a ∈ l, ∃ b ∈ m, R a b) ∧ ∀ b ∈ m, ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, by simp, h⟩
      · obtain ⟨b, hb, hr⟩ := ih.1 a ha; exact ⟨b, by simp [hb], hr⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, by simp, h⟩
      · obtain ⟨b, hb, hr⟩ := ih.2 a ha; exact ⟨b, by simp [hb], hr⟩

/-- `Extensions::find` is the specification's lookup. -/
theorem find_spec (e : cert.Extensions) (h : ExtsOk e) (id : Slice Std.U8) {i : List Nat}
    (hi : decodeOid (bytes id.val) = .ok i) :
    cert.Extensions.find e id ⦃ x => ∃ o, x = .Ok o ∧
      (extsOf e).find? (fun x => decide (x.id = i)) = o.map extOf ∧ ∀ a, o = some a → ExtOk a ⦄ := by
  obtain ⟨ts, h1, h2⟩ := ext_elems h
  obtain ⟨hf, hg⟩ := forall₂_mem h2
  unfold cert.Extensions.find
  refine WP.spec_bind (each_element_spec
    cert.KeepExtension.Insts.X509_verifyScanElementStepAOptionExtension e id none h1
    (fun pre s => (∀ a, s = some a → ExtOk a ∧ extOf a ∈ extsOf e ∧ (extOf a).id = i) ∧
      (s = none → ∀ t ∈ pre, ∀ b, extIn t = .ok b → b.id ≠ i)) (fun _ _ => False) (by simp) ?_) ?_
  · intro pre x post s hts hw ⟨hi1, hi2⟩
    change cert.KeepExtension.Insts.X509_verifyScanElementStepAOptionExtension.element id x s ⦃ _ ⦄
    unfold cert.KeepExtension.Insts.X509_verifyScanElementStepAOptionExtension.element
    obtain ⟨b, hb, _, hx⟩ := hf (elt x) (by simp [hts])
    refine WP.spec_bind (checked_extension_spec x.contents rfl hx) ?_
    rintro _ ⟨a, rfl, rfl, hok⟩
    accepted
    rw [slice_eq_spec, bind_ok]
    have hiff : bytes a.id.val = bytes id.val ↔ (extOf a).id = i := decodeOid_eq_iff hok hi
    by_cases he : bytes a.id.val = bytes id.val
    · simp only [he, decide_true, ite_true, WP.spec_ok]
      exact ⟨fun c hc => by cases hc; exact ⟨hok, hb, hiff.mp he⟩, by simp⟩
    · simp only [he, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      refine ⟨hi1, fun hs t ht b hb2 => ?_⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact hi2 hs t ht b hb2
      · simp only [List.mem_singleton] at ht
        subst ht
        rw [hx] at hb2; cases hb2
        exact fun h => he (hiff.mpr h)
  · rintro ⟨x, s⟩ hx
    cases x with
    | Err er => exact hx.elim
    | Ok u =>
      obtain ⟨h3, h4⟩ := hx
      simp only at h3 h4
      accepted
      simp only [WP.spec_ok]
      refine ⟨s, rfl, ?_, fun a ha => (h3 a ha).1⟩
      cases s with
      | none =>
        rw [Option.map_none, List.find?_eq_none]
        intro b hb
        obtain ⟨t, ht, _, hx⟩ := hg b hb
        simpa using h4 rfl t ht b hx
      | some a =>
        obtain ⟨_, h5, h6⟩ := h3 a rfl
        rw [← h6]
        exact find_nodup h.once h5

/-- A list of extensions is empty exactly when its contents octets are. -/
theorem extensions_empty (e : cert.Extensions) (h : ExtsOk e) :
    cert.Extensions.is_empty e = ok (extsOf e).isEmpty := by
  unfold cert.Extensions.is_empty core.slice.Slice.is_empty
  have hl := h.list
  congr 1
  have ht := (sequenceOf_ok hl).1
  by_cases hn : bytes e.val = []
  · rw [hn] at hl
    have : extsOf e = [] := by
      have : sequenceOf extension [] = .ok [] := rfl
      rw [this] at hl; simpa using hl.symm
    have hv : e.val = [] := by simpa [bytes] using hn
    simp [this, Slice.length, hv]
  · have hv : e.val ≠ [] := by simpa [bytes] using hn
    have hl2 : extsOf e ≠ [] := by
      intro h0
      rw [h0] at ht
      generalize hs : bytes e.val = s at ht hn
      cases ht with
      | nil => exact hn rfl
    simp [Slice.length, hv, hl2]

end X509Verify
