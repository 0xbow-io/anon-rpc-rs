import X509Verify.Proofs.Tls

/-!
# `MTCProof` (draft-ietf-plants-merkle-tree-certs-09 §6.2)

The decoder keeps the cosignatures as octets and reads them again for each lookup, so `ProofRel`
relates those octets to the specification's list.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

theorem branch_bind_some {T β : Type} (a : T) (f : _ → Result β) :
    Std.bind (core.option.Option.Insts.CoreOpsTry_traitTry.branch (some a)) f = f (.Continue a) := by
  rw [branch_some, bind_ok]
theorem branch_bind_none {T β : Type} (f : _ → Result β) :
    Std.bind (core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T)) f =
      f (.Break none) := by
  rw [branch_none, bind_ok]

theorem ReadsTls.cases {α β : Type} {t : mtc.Tls} {rel : α → β → Prop} {o : Option α}
    {t' : mtc.Tls} {y : Option (β × Bytes)} (h : ReadsTls t rel (o, t') y) :
    (o = none ∧ y = none) ∨ ∃ a b rest, o = some a ∧ y = some (b, rest) ∧ rel a b ∧ TlsOk t' ∧
      tls t' = rest ∧ t'.input = t.input ∧ t.pos.val ≤ t'.pos.val := by
  cases o with
  | none =>
    cases y with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some y => exact h.elim
  | some a =>
    cases y with
    | none => exact h.elim
    | some y => exact Or.inr ⟨a, y.1, y.2, rfl, rfl, h⟩

theorem tls_new_spec (s : Slice Std.U8) :
    mtc.Tls.new s = ok { input := s, pos := 0#usize } := rfl

theorem tls_start (s : Slice Std.U8) : tls { input := s, pos := 0#usize } = bytes s.val := by
  simp [tls, suffix]

theorem readVector_length {n lo hi : Nat} {b x r : Bytes} (h : readVector n lo hi b = some (x, r)) :
    lo ≤ x.length ∧ x.length ≤ hi := by
  unfold readVector at h
  cases hu : readUint n b with
  | none => rw [hu] at h; cases h
  | some y =>
    obtain ⟨len, rest⟩ := y
    rw [hu] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_take]; omega

/-! ## Items -/

/-- What `f` reads one after another from all of `b`. -/
def items {α : Type} (f : Bytes → Option (α × Bytes)) (b : Bytes) : Option (List α) :=
  readItems f b.length b

theorem readItems_fuel {α : Type} (f : Bytes → Option (α × Bytes)) :
    ∀ (n m : Nat) (b : Bytes), b.length ≤ n → b.length ≤ m → readItems f n b = readItems f m b
  | 0, m, b, hn, _ => by
    have : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; cases m <;> rfl
  | n + 1, 0, b, _, hm => by
    have : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rfl
  | n + 1, m + 1, [], _, _ => rfl
  | n + 1, m + 1, x :: b, hn, hm => by
    unfold readItems
    cases f (x :: b) with
    | none => rfl
    | some y =>
      obtain ⟨a, rest⟩ := y
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · rfl
      · rw [readItems_fuel f n m rest (by simp at *; omega) (by simp at *; omega)]

theorem items_nil {α : Type} (f : Bytes → Option (α × Bytes)) : items f [] = some [] := rfl

theorem items_none {α : Type} (f : Bytes → Option (α × Bytes)) {b : Bytes} (hb : b ≠ [])
    (h : f b = none) : items f b = none := by
  cases b with
  | nil => exact absurd rfl hb
  | cons x b =>
    unfold items
    rw [List.length_cons, readItems, h]
    · rfl
    · exact hb

theorem items_some {α : Type} (f : Bytes → Option (α × Bytes)) {b rest : Bytes} {a : α}
    (h : f b = some (a, rest)) (hl : rest.length < b.length) :
    items f b = (items f rest).map (a :: ·) := by
  cases b with
  | nil => simp at hl
  | cons x b =>
    unfold items
    rw [List.length_cons, readItems.eq_3 _ _ _ (by simp), h]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_right (by omega),
      readItems_fuel f b.length rest.length rest (by simp at hl; omega) (Nat.le_refl _)]
    cases readItems f rest.length rest <;> rfl

/-! ## Entry extensions -/

/-- One `MTCLogEntryExtension`, as `MtcProof.decode` reads it. -/
def entryExtension (x : Bytes) : Option (Bytes × Bytes) := do
  let (_, r) ← readUint 2 x
  readVector 2 0 65535 r

theorem check_entry_extensions_spec (ext : Slice Std.U8) :
    mtc.check_entry_extensions ext ⦃ r =>
      r.isSome = (items entryExtension (bytes ext.val)).isSome ⦄ := by
  unfold mtc.check_entry_extensions mtc.check_entry_extensions_loop
  rw [tls_new_spec, bind_ok]
  apply loop.spec_decr_nat (fun t : mtc.Tls => t.input.length - t.pos.val)
    (fun t => TlsOk t ∧ (items entryExtension (tls t)).isSome =
      (items entryExtension (bytes ext.val)).isSome)
  · rintro t ⟨ht, hi⟩
    unfold mtc.check_entry_extensions_loop.body
    rw [tls_is_empty t ht, bind_ok]
    by_cases he : tls t = []
    · rw [ite_eq_left (decide_eq_true he)]
      rw [he, items_nil] at hi
      simp only [WP.spec_ok]
      exact hi
    · rw [ite_eq_right (by simpa using he)]
      refine WP.spec_bind (uint_spec t ht 2#usize (by decide)) ?_
      rintro ⟨o, t1⟩ ⟨hr, hp⟩
      rcases hr.cases with ⟨rfl, hu⟩ | ⟨a, b, rest, rfl, hu, rfl, ht1, hrest, hin, hle⟩
      · rw [items_none _ he (by unfold entryExtension; rw [show readUint 2 _ = _ from hu]; rfl)] at hi
        simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, bind_ok,
          WP.spec_ok]
        exact hi
      · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some]
        refine WP.spec_bind (vector_spec t1 ht1 2#usize 0#usize 65535#usize (by decide) (by decide)) ?_
        rintro ⟨o, t2⟩ ⟨hr, hp2⟩
        have hf : entryExtension (tls t) = readVector 2 0 65535 (tls t1) := by
          unfold entryExtension; rw [show readUint 2 _ = _ from hu, hrest]; rfl
        rcases hr.cases with ⟨rfl, hv⟩ | ⟨v, w, rest2, rfl, hv, rfl, ht2, hrest2, hin2, hle2⟩
        · rw [items_none _ he (hf.trans hv)] at hi
          simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, bind_ok,
            WP.spec_ok]
          exact hi
        · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some, WP.spec_ok]
          have h1 := hp a rfl
          have h2 := hp2 v rfl
          simp only at h1 h2
          have e2 : (2#usize : Std.Usize).val = 2 := rfl
          unfold TlsOk at ht2
          rw [hin2, hin] at ht2
          have hlt : rest2.length < (tls t).length := by
            rw [← hrest2, tls_length, tls_length, hin2, hin]; omega
          rw [items_some _ (hf.trans hv) hlt, Option.isSome_map] at hi
          refine ⟨⟨by unfold TlsOk; rw [hin2, hin]; exact ht2, by rw [hrest2]; exact hi⟩, ?_⟩
          rw [hin2, hin]; omega
  · exact ⟨by simp [TlsOk], by rw [tls_start]⟩

/-! ## Cosignatures -/

def cosOf (c : mtc.Cosignature) : X509.Spec.Mtc.Cosignature :=
  ⟨bytes c.cosigner_id.val, bytes c.signature.val⟩

theorem cosignature_spec (t : mtc.Tls) (ht : TlsOk t) :
    mtc.cosignature t ⦃ x => ReadsTls t (fun a b => b = cosOf a ∧ a.signature.length ≤ 65535) x
      (readCosignature (tls t)) ∧ ∀ a, x.1 = some a → t.pos.val < x.2.pos.val ⦄ := by
  unfold mtc.cosignature readCosignature
  refine WP.spec_bind (vector_spec t ht 1#usize 1#usize 255#usize (by decide) (by decide)) ?_
  rintro ⟨o, t1⟩ ⟨hr, hp⟩
  rcases hr.cases with ⟨rfl, hv⟩ | ⟨a, b, rest, rfl, hv, rfl, ht1, hrest, hin, hle⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, bind_ok, WP.spec_ok]
    rw [show readVector 1 1 255 _ = _ from hv]
    simp [ReadsTls]
  · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some]
    rw [show readVector 1 1 255 _ = _ from hv]
    simp only [Option.bind_eq_bind, Option.bind_some]
    refine WP.spec_bind (vector_spec t1 ht1 2#usize 0#usize 65535#usize (by decide) (by decide)) ?_
    rintro ⟨o, t2⟩ ⟨hr, hp2⟩
    rcases hr.cases with ⟨rfl, hv2⟩ | ⟨v, w, rest2, rfl, hv2, rfl, ht2, hrest2, hin2, hle2⟩
    · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, bind_ok, WP.spec_ok]
      rw [← hrest, show readVector 2 0 65535 _ = _ from hv2]
      simp [ReadsTls]
    · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some, WP.spec_ok]
      rw [← hrest, show readVector 2 0 65535 _ = _ from hv2]
      have h1 := hp a rfl
      simp only at h1
      have e1 : (1#usize : Std.Usize).val = 1 := rfl
      have hl := (readVector_length hv2).2
      rw [bytes_length] at hl
      refine ⟨⟨⟨rfl, hl⟩, ht2, hrest2, hin2.trans hin, by simp only; omega⟩, ?_⟩
      rintro c -
      show t.pos.val < t2.pos.val; omega

theorem cosignature_at_spec (s : Slice Std.U8) (p : Std.Usize) (hp : p.val ≤ s.length) :
    mtc.cosignature_at s p ⦃ x => match x, readCosignature (suffix s p.val) with
      | none, none => True
      | some (c, next), some (d, rest) => d = cosOf c ∧ c.signature.length ≤ 65535 ∧
        next.val ≤ s.length ∧ suffix s next.val = rest ∧ p.val < next.val
      | _, _ => False ⦄ := by
  unfold mtc.cosignature_at
  refine WP.spec_bind (cosignature_spec { input := s, pos := p } hp) ?_
  rintro ⟨o, t1⟩ ⟨hr, hp1⟩
  rcases hr.cases with ⟨rfl, hv⟩ | ⟨a, b, rest, rfl, hv, hab, ht1, hrest, hin, hle⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, WP.spec_ok]
    rw [show readCosignature (suffix s p.val) = none from hv]
    trivial
  · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some, WP.spec_ok]
    rw [show readCosignature (suffix s p.val) = _ from hv]
    have h1 := hp1 a rfl
    simp only at hin h1
    unfold TlsOk at ht1
    rw [hin] at ht1
    exact ⟨hab.1, hab.2, ht1, by rw [← hrest, tls, hin], h1⟩

/-! ## Cosigner ID order -/

theorem id_before_loop_spec (a b : Slice Std.U8) (hl : a.length = b.length) :
    mtc.id_before_loop a b 0#usize ⦃ r =>
      r = decide ((bytes a.val).map (·.toNat) < (bytes b.val).map (·.toNat)) ⦄ := by
  unfold mtc.id_before_loop
  apply loop.spec_decr_nat (fun i : Std.Usize => a.length - i.val)
    (fun i => i.val ≤ a.length ∧
      (((bytes a.val).map (·.toNat) < (bytes b.val).map (·.toNat)) ↔
        ((suffix a i.val).map (·.toNat) < (suffix b i.val).map (·.toNat))))
  · rintro i ⟨hi, he⟩
    unfold mtc.id_before_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < a.length := by scalar_tac
      rw [index_usize_spec a i hlt', bind_ok, index_usize_spec b i (by omega), bind_ok]
      rw [suffix_cons a _ hlt', suffix_cons b _ (by omega), List.map_cons, List.map_cons,
        List.cons_lt_cons_iff, byte_toNat, byte_toNat] at he
      split
      · rename_i hne
        have hne' : (a.val[i.val]!).val ≠ (b.val[i.val]!).val :=
          fun h => (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq h)
        simp only [WP.spec_ok]
        rw [decide_eq_decide, he]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | h)
          · exact h
          · exact absurd h.1 hne'
      · rename_i heq
        have heq' : (a.val[i.val]!).val = (b.val[i.val]!).val := by
          rw [Bool.not_eq_true, bne_eq_false_iff_eq] at heq; rw [heq]
        step as ⟨i', hi'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [he, hi']
        constructor
        · rintro (h | h)
          · omega
          · exact h.2
        · intro h; exact Or.inr ⟨heq', h⟩
    · rename_i hge
      have h1 : suffix a i.val = [] := by
        rw [← List.length_eq_zero_iff, suffix_length]; scalar_tac
      have h2 : suffix b i.val = [] := by
        rw [← List.length_eq_zero_iff, suffix_length]; scalar_tac
      simp only [WP.spec_ok]
      rw [h1, h2] at he
      symm
      rw [decide_eq_false_iff_not, he]
      simp
  · exact ⟨by simp, by simp [suffix]⟩

theorem id_before_spec (a b : Slice Std.U8) :
    mtc.id_before a b ⦃ r => r = idBefore (bytes a.val) (bytes b.val) ⦄ := by
  unfold mtc.id_before idBefore
  simp only [bytes_length]
  split
  · rename_i hne
    have : a.val.length ≠ b.val.length := by scalar_tac
    simp only [WP.spec_ok]
    simp [this]
  · rename_i heq
    have : a.length = b.length := by scalar_tac
    have h' : a.val.length = b.val.length := this
    refine WP.spec_mono (id_before_loop_spec a b this) ?_
    rintro r rfl
    simp [h']

/-! ## Looking a cosignature up -/

/-- The cosignatures that `s` holds, as the specification reads them. -/
abbrev cosignatures (b : Bytes) : Option (List X509.Spec.Mtc.Cosignature) := items readCosignature b

/-- One cosignature off the front. -/
theorem cosignatures_step {s : Slice Std.U8} {p : Nat} {c : X509.Spec.Mtc.Cosignature} {rest : Bytes}
    {n : Nat} (hr : readCosignature (suffix s p) = some (c, rest)) (hn : suffix s n = rest)
    (hp : p < n) (hs : n ≤ s.length) :
    cosignatures (suffix s p) = (cosignatures (suffix s n)).map (c :: ·) := by
  rw [← hn] at hr
  exact items_some _ hr (by rw [suffix_length, suffix_length]; omega)

/-- The list with the cosignature before it, if there is one. -/
def after (prev : Option X509.Spec.Mtc.Cosignature) (l : List X509.Spec.Mtc.Cosignature) :
    List Bytes := (prev.toList ++ l).map (·.cosignerId)

/-- Whether the cosignatures from `b` decode with their cosigner IDs in order after `prev`'s. -/
def orderedFrom (prev : Option X509.Spec.Mtc.Cosignature) (b : Bytes) : Bool :=
  match cosignatures b with
  | none => false
  | some l => strictlyOrdered (after prev l)

/-- `previous` is the position of `prev`, the cosignature before `pos`. -/
def PreviousAt (s : Slice Std.U8) (previous : Option Std.Usize)
    (prev : Option X509.Spec.Mtc.Cosignature) : Prop :=
  match previous, prev with
  | none, none => True
  | some q, some c => q.val ≤ s.length ∧ ∃ rest, readCosignature (suffix s q.val) = some (c, rest)
  | _, _ => False

theorem in_order_spec (s : Slice Std.U8) (previous : Option Std.Usize)
    (prev : Option X509.Spec.Mtc.Cosignature) (h : PreviousAt s previous prev) (id : Slice Std.U8) :
    mtc.in_order s previous id ⦃ r =>
      r = (prev.all fun c => idBefore c.cosignerId (bytes id.val)) ⦄ := by
  unfold mtc.in_order
  cases previous with
  | none =>
    cases prev with
    | some _ => exact h.elim
    | none => simp [WP.spec_ok]
  | some q =>
    cases prev with
    | none => exact h.elim
    | some c =>
      obtain ⟨hq, rest, hr⟩ := h
      refine WP.spec_bind (cosignature_at_spec s q hq) ?_
      rintro (_ | ⟨d, n⟩) hx
      · rw [hr] at hx; exact hx.elim
      · rw [hr] at hx
        simp only
        refine WP.spec_mono (id_before_spec _ _) ?_
        rintro r rfl
        rw [hx.1]; rfl

theorem next_cosignature_spec (s : Slice Std.U8) (previous : Option Std.Usize)
    (prev : Option X509.Spec.Mtc.Cosignature) (h : PreviousAt s previous prev) (pos : Std.Usize)
    (hpos : pos.val < s.length) :
    mtc.next_cosignature s previous pos ⦃ r => match r with
      | none => orderedFrom prev (suffix s pos.val) = false
      | some n => pos.val < n.val ∧ n.val ≤ s.length ∧ ∃ c, PreviousAt s (some pos) (some c) ∧
          orderedFrom prev (suffix s pos.val) = orderedFrom (some c) (suffix s n.val) ⦄ := by
  unfold mtc.next_cosignature
  refine WP.spec_bind (cosignature_at_spec s pos (by omega)) ?_
  have hne : suffix s pos.val ≠ [] := by
    rw [ne_eq, ← List.length_eq_zero_iff, suffix_length]; omega
  rintro (_ | ⟨c, n⟩) hx
  · cases hr : readCosignature (suffix s pos.val) with
    | some y => rw [hr] at hx; exact hx.elim
    | none =>
      simp only [branch_bind_none, residual_none, WP.spec_ok]
      unfold orderedFrom
      rw [show cosignatures _ = none from items_none _ hne hr]
  · cases hr : readCosignature (suffix s pos.val) with
    | none => rw [hr] at hx; exact hx.elim
    | some y =>
      obtain ⟨d, rest⟩ := y
      rw [hr] at hx
      obtain ⟨rfl, _, hn, hs, hlt⟩ := hx
      simp only [branch_bind_some, Aeneas.Std.uncurry_apply_pair]
      refine WP.spec_bind (in_order_spec s previous prev h c.cosigner_id) ?_
      rintro b rfl
      have hstep := cosignatures_step hr hs hlt hn
      cases hl : cosignatures (suffix s n.val) with
      | none =>
        have h1 : orderedFrom prev (suffix s pos.val) = false := by
          unfold orderedFrom; rw [hstep, hl]; rfl
        have h2 : orderedFrom (some (cosOf c)) (suffix s n.val) = false := by
          unfold orderedFrom; rw [hl]
        split
        · simp only [WP.spec_ok]
          exact ⟨hlt, hn, _, ⟨by omega, _, hr⟩, by rw [h1, h2]⟩
        · simp only [WP.spec_ok]; exact h1
      | some l =>
        have h1 : orderedFrom prev (suffix s pos.val) =
            ((prev.all fun d => idBefore d.cosignerId (bytes c.cosigner_id.val)) &&
              orderedFrom (some (cosOf c)) (suffix s n.val)) := by
          unfold orderedFrom
          rw [hstep, hl]
          cases prev with
          | none => simp [after]
          | some d => simp [after, strictlyOrdered, cosOf]
        split
        · rename_i hb
          simp only [WP.spec_ok]
          exact ⟨hlt, hn, _, ⟨by omega, _, hr⟩, by rw [h1, hb, Bool.true_and]⟩
        · rename_i hb
          simp only [WP.spec_ok]
          rw [h1, Bool.eq_false_iff.mpr hb, Bool.false_and]

theorem orderedFrom_nil (prev : Option X509.Spec.Mtc.Cosignature) : orderedFrom prev [] = true := by
  unfold orderedFrom
  rw [show cosignatures [] = some [] from items_nil _]
  cases prev <;> simp [after, strictlyOrdered]

theorem check_cosignatures_spec (s : Slice Std.U8) :
    mtc.check_cosignatures s ⦃ r => r.isSome = orderedFrom none (bytes s.val) ⦄ := by
  unfold mtc.check_cosignatures mtc.check_cosignatures_loop
  apply loop.spec_decr_nat (fun x : Option Std.Usize × Std.Usize => s.length - x.2.val)
    (fun x => x.2.val ≤ s.length ∧ ∃ prev, PreviousAt s x.1 prev ∧
      orderedFrom none (bytes s.val) = orderedFrom prev (suffix s x.2.val))
  · rintro ⟨previous, pos⟩ ⟨hp, prev, hprev, he⟩
    simp only at hp hprev he ⊢
    unfold mtc.check_cosignatures_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : pos.val < s.length := by scalar_tac
      refine WP.spec_bind (next_cosignature_spec s previous prev hprev pos hlt') ?_
      rintro (_ | n) hx
      · simp only [branch_bind_none, residual_none, bind_ok, WP.spec_ok]
        rw [he, hx]; rfl
      · obtain ⟨h1, h2, c, h3, h4⟩ := hx
        simp only [branch_bind_some, WP.spec_ok]
        exact ⟨⟨h2, some c, h3, by rw [he, h4]⟩, by omega⟩
    · rename_i hge
      have hpe : pos.val = s.length := by scalar_tac
      have hnil : suffix s pos.val = [] := by
        rw [← List.length_eq_zero_iff, suffix_length]; omega
      simp only [WP.spec_ok]
      rw [he, hnil, orderedFrom_nil]; rfl
  · exact ⟨by simp, none, trivial, by simp [suffix]⟩

theorem cosignature_position_spec (s id : Slice Std.U8) (l : List X509.Spec.Mtc.Cosignature)
    (hl : cosignatures (bytes s.val) = some l) :
    mtc.cosignature_position s id ⦃ r => match r with
      | none => l.find? (fun c => c.cosignerId == bytes id.val) = none
      | some p => p.val ≤ s.length ∧ ∃ c rest, readCosignature (suffix s p.val) = some (c, rest) ∧
          l.find? (fun c => c.cosignerId == bytes id.val) = some c ⦄ := by
  unfold mtc.cosignature_position mtc.cosignature_position_loop
  rw [tls_new_spec, bind_ok]
  apply loop.spec_decr_nat (fun t : mtc.Tls => t.input.length - t.pos.val)
    (fun t => TlsOk t ∧ t.input = s ∧ ∃ m, cosignatures (tls t) = some m ∧
      l.find? (fun c => c.cosignerId == bytes id.val) =
        m.find? (fun c => c.cosignerId == bytes id.val))
  · rintro t ⟨ht, hin, m, hm, hf⟩
    unfold mtc.cosignature_position_loop.body
    rw [tls_is_empty t ht, bind_ok]
    by_cases he : tls t = []
    · rw [ite_eq_left (decide_eq_true he)]
      rw [he, show cosignatures [] = some [] from items_nil _] at hm
      cases hm
      simp only [WP.spec_ok]
      exact hf
    · rw [ite_eq_right (by simpa using he)]
      refine WP.spec_bind (cosignature_spec t ht) ?_
      rintro ⟨o, t1⟩ ⟨hr, hp⟩
      rcases hr.cases with ⟨rfl, hu⟩ | ⟨a, b, rest, rfl, hu, ⟨rfl, _⟩, ht1, hrest, hin1, hle⟩
      · rw [show cosignatures _ = none from items_none _ he hu] at hm; cases hm
      · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some]
        rw [slice_eq_spec, bind_ok]
        have h1 := hp a rfl
        simp only at h1
        unfold TlsOk at ht1
        rw [hin1] at ht1
        rw [show cosignatures _ = _ from
          items_some _ hu (by rw [← hrest, tls_length, tls_length, hin1]; omega)] at hm
        cases hm2 : items readCosignature rest with
        | none => rw [hm2] at hm; cases hm
        | some m2 =>
          rw [hm2] at hm
          cases hm
          rw [List.find?_cons] at hf
          by_cases hid : bytes a.cosigner_id.val = bytes id.val
          · rw [ite_eq_left (decide_eq_true hid)]
            simp only [WP.spec_ok]
            rw [show (cosOf a).cosignerId = bytes id.val from hid] at hf
            simp only [beq_self_eq_true] at hf
            refine ⟨?_, cosOf a, rest, ?_, hf⟩
            · rw [← hin]; exact ht
            · rw [← hin]; exact hu
          · rw [ite_eq_right (by simpa using hid)]
            rw [show ((cosOf a).cosignerId == bytes id.val) = false from
              by simpa [cosOf] using hid] at hf
            simp only [WP.spec_ok]
            exact ⟨⟨by unfold TlsOk; rw [hin1]; exact ht1, hin1.trans hin, m2,
              by rw [hrest]; exact hm2, hf⟩, by rw [hin1]; omega⟩
  · exact ⟨by simp [TlsOk], rfl, l, by rw [tls_start]; exact hl, rfl⟩

/-! ## The proof -/

/-- The decoded proof is the specification's. -/
structure ProofRel (p : mtc.MtcProof) (q : X509.Spec.Mtc.MtcProof) : Prop where
  extensions : bytes p.extensions.val = q.extensions
  extensions_length : p.extensions.length ≤ 65537
  start : p.start.val = q.start
  stop : p.«end».val = q.stop
  inclusion : bytes p.inclusion_proof.val = q.inclusionProof
  signatures : cosignatures (bytes p.signatures.val) = some q.signatures
  ordered : strictlyOrdered (q.signatures.map (·.cosignerId)) = true

theorem signature_of_spec {p : mtc.MtcProof} {q : X509.Spec.Mtc.MtcProof} (h : ProofRel p q)
    (id : Slice Std.U8) :
    mtc.MtcProof.signature_of p id ⦃ r =>
      r.map (fun s => bytes s.val) =
        (q.signatures.find? (fun c => c.cosignerId == bytes id.val)).map (·.signature) ∧
      ∀ s, r = some s → s.length ≤ 65535 ⦄ := by
  unfold mtc.MtcProof.signature_of
  refine WP.spec_bind (cosignature_position_spec p.signatures id _ h.signatures) ?_
  rintro (_ | pos) hx
  · simp only [branch_bind_none, residual_none, WP.spec_ok]
    rw [hx]; simp
  · obtain ⟨hp, c, rest, hr, hf⟩ := hx
    simp only [branch_bind_some]
    refine WP.spec_bind (cosignature_at_spec p.signatures pos hp) ?_
    rintro (_ | ⟨d, n⟩) hx
    · rw [hr] at hx; exact hx.elim
    · rw [hr] at hx
      simp only [branch_bind_some, Aeneas.Std.uncurry_apply_pair, WP.spec_ok]
      rw [hf, hx.1]
      exact ⟨rfl, by rintro _ ⟨⟩; exact hx.2.1⟩

/-- `s[..e]`. -/
theorem index_to_spec {α : Type} (s : Slice α) (e : Std.Usize) (h : e.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s
      { «end» := e } ⦃ r => r.val = s.val.take e.val ⦄ := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left h]
  simp only [WP.spec_ok, Slice.from_val]
  rw [List.slice, List.drop_zero, Nat.sub_zero]

theorem shl_24 : (1#usize <<< 24#i32 : Result Std.Usize) ⦃ i => i.val = 2 ^ 24 ⦄ := by
  have hs : 2 ^ 24 < Usize.size := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
  refine WP.spec_mono (Usize.ShiftLeft_IScalar_spec 1#usize 24#i32 (by simp) (by
    have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    rcases System.Platform.numBits_eq with h | h <;> simp [h])) ?_
  rintro i ⟨h, -⟩
  rw [h]
  simpa using Nat.mod_eq_of_lt hs

/-- Both give nothing, or both give related values. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem mtc_proof_decode_spec (input : Slice Std.U8) :
    mtc.MtcProof.decode input ⦃ r =>
      OptRel (fun p q => ProofRel p q ∧ p.extensions.length + 17 ≤ input.length) r (X509.Spec.Mtc.MtcProof.decode (bytes input.val)) ⦄ := by
  unfold mtc.MtcProof.decode X509.Spec.Mtc.MtcProof.decode
  rw [tls_new_spec, bind_ok]
  have ht0 : TlsOk { input, pos := 0#usize } := by simp [TlsOk]
  refine WP.spec_bind (vector_spec _ ht0 2#usize 0#usize 65535#usize (by decide) (by decide)) ?_
  rw [tls_start]
  rintro ⟨o, t1⟩ ⟨hr, hp⟩
  rcases hr.cases with ⟨rfl, hv⟩ | ⟨ext, b, rest, rfl, hv, rfl, ht1, hrest, hin, hle⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, WP.spec_ok]
    rw [show readVector 2 0 65535 _ = _ from hv]; trivial
  rw [show readVector 2 0 65535 _ = _ from hv]
  simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some, Option.bind_eq_bind, Option.bind_some]
  have hext := (readVector_length hv).2
  rw [bytes_length] at hext
  have hp1 := hp ext rfl
  simp only at hp1
  refine WP.spec_bind (check_entry_extensions_spec ext) ?_
  intro o ho
  have hitems : readItems (fun x => (readUint 2 x).bind fun __do_lift =>
      readVector 2 0 65535 __do_lift.2) (bytes ext.val).length (bytes ext.val) =
      items entryExtension (bytes ext.val) := rfl
  rw [hitems]
  cases hi : items entryExtension (bytes ext.val) with
  | none =>
    rw [hi] at ho
    cases o with
    | some _ => cases ho
    | none => simp only [branch_bind_none, residual_none, WP.spec_ok]; trivial
  | some l =>
  rw [hi] at ho
  cases o with
  | none => cases ho
  | some u =>
  simp only [branch_bind_some, Functor.discard, Functor.mapConst, Option.map_eq_map, Option.map_some,
    Option.bind_some, Function.comp, Functor.map]
  refine WP.spec_bind (uint_spec t1 ht1 6#usize (by decide)) ?_
  rw [hrest]
  rintro ⟨o, t2⟩ ⟨hr, hp2⟩
  rcases hr.cases with ⟨rfl, hv⟩ | ⟨start, b, rest2, rfl, hv2, rfl, ht2, hrest2, hin2, hle⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, WP.spec_ok]
    rw [show readUint 6 _ = _ from hv]; trivial
  rw [show readUint 6 _ = _ from hv2]
  simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some, Option.bind_some]
  refine WP.spec_bind (uint_spec t2 ht2 6#usize (by decide)) ?_
  rw [hrest2]
  rintro ⟨o, t3⟩ ⟨hr, hp3⟩
  rcases hr.cases with ⟨rfl, hv⟩ | ⟨stop, b, rest3, rfl, hv3, rfl, ht3, hrest3, hin3, hle⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, WP.spec_ok]
    rw [show readUint 6 _ = _ from hv]; trivial
  rw [show readUint 6 _ = _ from hv3]
  simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some, Option.bind_some]
  refine WP.spec_bind (vector_spec t3 ht3 2#usize 0#usize 65535#usize (by decide) (by decide)) ?_
  rw [hrest3]
  rintro ⟨o, t4⟩ ⟨hr, hp4⟩
  rcases hr.cases with ⟨rfl, hv⟩ | ⟨proof, b, rest4, rfl, hv4, rfl, ht4, hrest4, hin4, hle⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, WP.spec_ok]
    rw [show readVector 2 0 65535 _ = _ from hv]; trivial
  rw [show readVector 2 0 65535 _ = _ from hv4]
  simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some, Option.bind_some]
  refine WP.spec_bind shl_24 ?_
  intro i hi1
  step as ⟨i1, hi2⟩
  have hiv : i1.val = 2 ^ 24 - 1 := by rw [hi2, hi1]
  refine WP.spec_bind (vector_spec t4 ht4 3#usize 0#usize i1 (by decide) (by decide)) ?_
  rw [hrest4, hiv]
  rintro ⟨o, t5⟩ ⟨hr, hp5⟩
  rcases hr.cases with ⟨rfl, hv⟩ | ⟨sigs, b, rest5, rfl, hv5, rfl, ht5, hrest5, hin5, hle⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_none, residual_none, WP.spec_ok]
    rw [show readVector 3 0 (2 ^ 24 - 1) _ = _ from hv]; trivial
  rw [show readVector 3 0 (2 ^ 24 - 1) _ = _ from hv5]
  simp only [Aeneas.Std.uncurry_apply_pair, branch_bind_some, Option.bind_some]
  rw [tls_is_empty t5 ht5, bind_ok, hrest5]
  by_cases he : rest5 = []
  swap
  · rw [ite_eq_right (by simpa using he), ite_eq_left (by simpa using he)]
    simp only [WP.spec_ok]
    trivial
  rw [ite_eq_left (by simpa using he), ite_eq_right (by simpa using he)]
  refine WP.spec_bind (check_cosignatures_spec sigs) ?_
  intro o ho
  rw [show readItems readCosignature (bytes sigs.val).length (bytes sigs.val) =
    cosignatures (bytes sigs.val) from rfl]
  unfold orderedFrom at ho
  cases hl : cosignatures (bytes sigs.val) with
  | none =>
    rw [hl] at ho
    cases o with
    | some _ => cases ho
    | none => simp only [branch_bind_none, residual_none, WP.spec_ok]; trivial
  | some l =>
  rw [hl] at ho
  simp only [after, Option.toList_none, List.nil_append] at ho
  simp only [Option.bind_some]
  cases hs : strictlyOrdered (l.map (·.cosignerId)) with
  | false =>
    rw [hs] at ho
    cases o with
    | some _ => cases ho
    | none => simp only [branch_bind_none, residual_none, WP.spec_ok]; trivial
  | true =>
  rw [hs] at ho
  cases o with
  | none => cases ho
  | some u =>
  simp only [branch_bind_some]
  have hmax : input.length ≤ Usize.max := input.property
  unfold TlsOk at ht1
  rw [hin] at ht1
  have hl0 : (Slice.len ext).val = ext.length := by simp
  step as ⟨i3, hi3⟩
  have h3 : i3.val = 2 + ext.length := by rw [hi3]; simp
  have hle1 : 2 + ext.length ≤ input.length := by
    have e2 : (2#usize : Std.Usize).val = 2 := rfl
    have hz : (0#usize : Std.Usize).val = 0 := rfl
    rw [hp1, e2, hz] at ht1
    simpa using ht1
  refine WP.spec_bind (index_to_spec input i3 (by omega)) ?_
  intro e he'
  simp only [WP.spec_ok]
  have hel : e.length = 2 + ext.length := by
    show e.val.length = _
    rw [he', List.length_take, h3]
    have : input.val.length = input.length := rfl
    omega
  have hsize : e.length + 17 ≤ input.length := by
    have q2 := hp2 start rfl
    have q3 := hp3 stop rfl
    have q4 := hp4 proof rfl
    have q5 := hp5 sigs rfl
    unfold TlsOk at ht5
    rw [hin5, hin4, hin3, hin2, hin] at ht5
    have c6 : (6#usize : Std.Usize).val = 6 := rfl
    have c2 : (2#usize : Std.Usize).val = 2 := rfl
    have c3 : (3#usize : Std.Usize).val = 3 := rfl
    have c0 : (0#usize : Std.Usize).val = 0 := rfl
    simp only [c6, c2, c3, c0] at q2 q3 q4 q5 hp1 ht5
    omega
  refine ⟨⟨?_, (show e.length ≤ 65537 by rw [hel]; exact Nat.add_le_add_left hext 2), rfl, rfl,
    rfl, hl, hs⟩, hsize⟩
  show bytes e.val = (bytes input.val).take (2 + (bytes ext.val).length)
  rw [he', h3, bytes_length]
  simp [bytes, List.map_take, Slice.length]

end X509Verify
