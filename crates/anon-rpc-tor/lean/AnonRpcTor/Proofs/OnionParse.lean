/-
`read_outer` and `Outer::parse` (`src/onion/desc.rs`) against rend-spec-v3 section 2.4: a
document `Outer::parse` accepts has the model's items (`Spec.OnionNetdoc.items`), these meet the
outer rules (`outerItemsOk`: each item its own rule, each of the six keywords exactly once), the
first item is `hs-descriptor` and the last `signature`, and the fields `fields_ok` states are those
of the items with their keywords (`outerItem`).
-/
import AnonRpcTor.Proofs.OnionSection

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionNetdoc

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionNetdoc
open AnonRpcTor.Spec.Netdoc (ascii asciiBounded peekLine)
open AnonRpcTor.Proofs.Lexer (sv Inv)
open AnonRpcTor.Proofs.OnionCertified (bind_ok_inv of_spec)

set_option linter.unusedSimpArgs false

/-! ## The model's items advance -/

theorem objectAt_gt (text : List Nat) (p : Nat) (o : AnonRpcTor.Spec.Netdoc.Object) (q : Nat)
    (h : AnonRpcTor.Spec.Netdoc.objectAt text p = .ok (o, q)) : p < q := by
  unfold AnonRpcTor.Spec.Netdoc.objectAt at h
  split at h
  · cases h
  · rename_i bgn n hpk
    have hn := (peekLine_pos _ _ _ hpk).1
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              omega
            · cases h

theorem objectOf_ge (text : List Nat) (p : Nat) (o : Option Obj) (q : Nat)
    (h : objectOf text p = .ok (o, q)) : p ≤ q := by
  unfold objectOf at h
  split at h
  · split at h
    · cases h
    · rename_i ob q' hob
      have := objectAt_gt _ _ _ _ hob
      split at h
      · cases h
      · split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          omega
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    omega

/-- Each item ends after it starts, so the reader's loop advances. -/
theorem itemAt_gt (text : List Nat) (pos : Nat) (it : Item) (q : Nat)
    (h : itemAt text pos = .ok (it, q)) : pos < q := by
  unfold itemAt at h
  split at h
  · cases h
  · rename_i line n hpk
    have hn := (peekLine_pos _ _ _ hpk).1
    rcases hob : objectOf text (pos + n) with _ | ⟨o, q'⟩
    · simp only [hob] at h
      repeat' split at h
      all_goals cases h
    · have := objectOf_ge _ _ _ _ hob
      simp only [hob] at h
      repeat' split at h
      all_goals (try simp only [Except.ok.injEq, Prod.mk.injEq] at h)
      all_goals (try cases h)
      all_goals omega

theorem itemsFrom_end (text : List Nat) (pos : Nat) (h : ¬ pos < text.length) :
    itemsFrom text pos = .ok [] := by
  rw [itemsFrom]; simp [h]

theorem itemsFrom_step (text : List Nat) (pos : Nat) (h : pos < text.length) (it : Item) (q : Nat)
    (hi : itemAt text pos = .ok (it, q)) :
    itemsFrom text pos = (itemsFrom text q).map (it :: ·) := by
  rw [itemsFrom]
  simp only [h, if_true, hi, itemAt_gt _ _ _ _ hi]
  cases itemsFrom text q <;> rfl

/-! ## `all_present` -/

theorem all_present_true {N : Std.Usize} (rules : Std.Array onion.rules.Rule N)
    (seen : Std.Array Bool N) :
    onion.rules.all_present rules seen ⦃ b => b = true → ∀ j < N.val, ∀ r,
      rules.val[j]? = some r → r.required = true → seen.val[j]? = some true ⦄ := by
  unfold onion.rules.all_present onion.rules.all_present_loop
  apply loop.spec_decr_nat (fun (s : Bool × Std.Usize) => N.val + 1 - s.2.val)
    (fun s => s.2.val ≤ N.val ∧ (s.1 = true → ∀ j < s.2.val, ∀ r,
      rules.val[j]? = some r → r.required = true → seen.val[j]? = some true))
  · rintro ⟨present, index⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv ⊢
    unfold onion.rules.all_present_loop.body
    split
    · rename_i hlt
      have hlt' : index.val < N.val := by scalar_tac
      have hrl : rules.val.length = N.val := by simp
      have hsl : seen.val.length = N.val := by simp
      simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.get, core.option.OptionShared0T.copied, onion.rules.Rule.new,
        core.option.Option.unwrap_or, Slice.getElem?_Usize_eq, Std.Array.val_to_slice]
      obtain ⟨r0, hr0⟩ : ∃ r, rules.val[index.val]? = some r :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨s0, hs0⟩ : ∃ s, seen.val[index.val]? = some s :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hr0]
      simp only [Option.getD_some]
      rw [hs0]
      cases present with
      | false =>
        simp only [Bool.false_eq_true, if_false, bind_ok]
        step as ⟨i1, hi1⟩
        exact ⟨by omega, (fun h => by cases h), by omega⟩
      | true =>
        simp only [if_true]
        cases hreq : r0.required with
        | false =>
          simp only [Bool.false_eq_true, if_false, bind_ok, decide_true, decide_not]
          step as ⟨i1, hi1⟩
          refine ⟨by omega, (fun _ j hj r hr hrq => ?_), by omega⟩
          by_cases hji : j = index.val
          · subst hji; rw [hr0] at hr; cases hr; rw [hreq] at hrq; cases hrq
          · exact hinv rfl j (by omega) r hr hrq
        | true =>
          simp only [if_true, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
            core.cmp.PartialEqBool, bind_ok]
          cases s0 with
          | false =>
            simp only [core.cmp.impls.PartialEqBool.eq, bind_ok]
            step as ⟨i1, hi1⟩
            exact ⟨by omega, (fun h => by simp at h), by omega⟩
          | true =>
            simp only [core.cmp.impls.PartialEqBool.eq, bind_ok]
            step as ⟨i1, hi1⟩
            refine ⟨by omega, (fun _ j hj r hr hrq => ?_), by omega⟩
            by_cases hji : j = index.val
            · subst hji; exact hs0
            · exact hinv rfl j (by omega) r hr hrq
    · rw [WP.spec_ok]
      intro hp j hj
      apply hinv hp j
      scalar_tac
  · exact ⟨by simp, fun _ j hj => absurd hj (by simp)⟩

/-! ## `Section::finish` -/

theorem outerRule_required (i : Nat) : (outerRule i).required = true := by
  unfold outerRule; split <;> rfl

/-- A section that `finish` accepts has seen each of the six keywords exactly once. -/
theorem section_finish_spec (T : List Nat) (sec : onion.rules.Section 6#usize) (pre : List Item)
    (hs : SecRel T sec pre) :
    onion.rules.Section.finish sec ⦃ r => r = .Ok () → ∀ i < 6, outerCount T pre i = 1 ⦄ := by
  unfold onion.rules.Section.finish
  step with all_present_true sec.rules sec.seen as ⟨b, hp⟩
  cases b
  · simp [WP.spec_ok]
  simp only [if_true, WP.spec_ok]
  intro _ i hi
  obtain ⟨_, hseen, _⟩ := hs.2 i hi
  have hr : sec.rules.val[i]? = some (outerRule i) := by rw [hs.1]; exact outerRules_get i hi
  have := hp rfl i (by simpa using hi) _ hr (outerRule_required i)
  rw [hseen] at this
  simpa using this

/-! ## The reader's loop -/

/-- `Item::keyword` gives the item's keyword octets. -/
def KwOk (text : Str) (x : onion.rules.Item) : Prop :=
  ∃ s, onion.rules.Item.impl.keyword x text = ok s ∧ nats (sv s) = (itemOf x).kw (nats (sv text))

/-- The first and last of the items read so far. -/
def EndsOf (text : Str) (ends : Option (onion.rules.Item × onion.rules.Item)) (pre : List Item) :
    Prop :=
  match ends with
  | none => pre = []
  | some (f, l) => pre.head? = some (itemOf f) ∧ pre.getLast? = some (itemOf l) ∧
      KwOk text f ∧ KwOk text l

theorem endsOf_snoc (text : Str) (ends : Option (onion.rules.Item × onion.rules.Item))
    (pre : List Item) (it : onion.rules.Item) (h : EndsOf text ends pre) (hk : KwOk text it) :
    EndsOf text (some ((match ends with | none => it | some p => p.1), it)) (pre ++ [itemOf it]) := by
  unfold EndsOf at h ⊢
  cases ends with
  | none => simp only at h ⊢; subst h; simp [hk]
  | some p =>
    obtain ⟨f, l⟩ := p
    simp only at h ⊢
    refine ⟨?_, by simp, h.2.2.1, hk⟩
    cases pre with
    | nil => simp at h
    | cons x xs => simpa using h.1

/-- The loop's state: the section holds the items read so far, which meet their rules, and the
model's items are those followed by the items from the lexer's position. -/
def OuterLoopInv (text : Str) (st : onion.rules.Section 6#usize × onion.rules.Items ×
    Option (onion.rules.Item × onion.rules.Item)) : Prop :=
  st.2.1.lexer.text = text ∧ Inv st.2.1.lexer ∧ st.2.1.failed = false ∧
    ∃ pre, SecRel (nats (sv text)) st.1 pre ∧ (∀ it ∈ pre, outerItemOk (nats (sv text)) it = true) ∧
      itemsFrom (nats (sv text)) 0 =
        (itemsFrom (nats (sv text)) st.2.1.lexer.position.val).map (pre ++ ·) ∧
      EndsOf text st.2.2 pre

/-- What the loop returns when it accepts. -/
def OuterLoopPost (text : Str) (y : (core.result.Result (Option (onion.rules.Item × onion.rules.Item))
    onion.rules.NetdocError) × onion.rules.Section 6#usize) : Prop :=
  ∀ ends, y.1 = .Ok ends → ∃ its, itemsFrom (nats (sv text)) 0 = .ok its ∧
    outerItemsOk (nats (sv text)) its ∧ SecRel (nats (sv text)) y.2 its ∧ EndsOf text ends its

theorem nats_sv_length (t : Str) : (nats (sv t)).length = (sv t).length := by simp [nats]

theorem read_outer_body_spec (text : Str) (ha : asciiBounded (nats (sv text)))
    (sec : onion.rules.Section 6#usize) (items : onion.rules.Items)
    (ends : Option (onion.rules.Item × onion.rules.Item)) (hinv : OuterLoopInv text (sec, items, ends)) :
    onion.desc.read_outer_loop.body text sec items ends ⦃ r =>
    match r with
    | .done y => OuterLoopPost text y
    | .cont x' => OuterLoopInv text x' ∧
        (nats (sv text)).length - x'.2.1.lexer.position.val <
          (nats (sv text)).length - items.lexer.position.val ⦄ := by
  obtain ⟨htext, hI, hf, pre, hs, hok, hits, hends⟩ := hinv
  dsimp only at htext hI hf hs hits hends
  unfold onion.desc.read_outer_loop.body
  step with next_item_spec items hI (by rw [htext]; exact ha) hf as ⟨o, items1, ht1, hI1, hpos1, hcase⟩
  rw [htext] at hcase
  have hTl := nats_sv_length text
  split at hcase
  · rename_i hlt
    split at hcase
    · obtain ⟨rfl, _⟩ := hcase
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok, OuterLoopPost]
      simp
    · rename_i it q hit
      obtain ⟨it', rfl, hit', hq, hf1⟩ := hcase
      subst hit'
      have hgt := itemAt_gt _ _ _ _ hit
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hbnd : natBnd (nats (sv text)) items.lexer.position.val = true := by
        rw [← isCharBoundary_eq, ← htext]; exact hI.2.1
      obtain ⟨kw, hkw, hkwv⟩ := item_keyword_spec text ha _ hbnd it' q hit
      rcases ends with _ | ⟨f0, l0⟩
      all_goals simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, hkw]
      all_goals
        step as ⟨o1, ho1, ho16⟩
        step with section_add_spec text ha sec pre hs it' kw hkw hkwv o1 ho1 ho16 as ⟨r1, sec1, hadd⟩
        cases r1 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok, OuterLoopPost]
          simp
        | Ok u =>
          obtain ⟨hok1, hs1⟩ := hadd rfl
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
          refine ⟨⟨by rw [ht1, htext], hI1, hf1, pre ++ [itemOf it'], hs1, ?_, ?_, ?_⟩, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hok x hx
            · simp at hx; subst hx; exact hok1
          · rw [hits, hq, itemsFrom_step _ _ (by omega) _ _ hit]
            cases itemsFrom (nats (sv text)) q <;> simp [Except.map]
          · exact endsOf_snoc text _ pre it' hends ⟨kw, hkw, hkwv⟩
          · omega
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := hcase
    simp only []
    step with section_finish_spec (nats (sv text)) sec pre hs as ⟨rf, hrf⟩
    cases rf with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok, OuterLoopPost]
      simp
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      intro ends' h'
      simp only [core.result.Result.Ok.injEq] at h'
      subst h'
      refine ⟨pre, ?_, ⟨hok, hrf rfl⟩, hs, hends⟩
      rw [hits, itemsFrom_end _ _ (by omega)]
      simp [Except.map]

theorem read_outer_loop_spec (text : Str) (ha : asciiBounded (nats (sv text)))
    (sec : onion.rules.Section 6#usize) (items : onion.rules.Items)
    (ends : Option (onion.rules.Item × onion.rules.Item)) (hinv : OuterLoopInv text (sec, items, ends)) :
    onion.desc.read_outer_loop text sec items ends ⦃ y => OuterLoopPost text y ⦄ := by
  unfold onion.desc.read_outer_loop
  apply loop.spec_decr_nat
    (fun (st : onion.rules.Section 6#usize × onion.rules.Items ×
      Option (onion.rules.Item × onion.rules.Item)) =>
      (nats (sv text)).length - st.2.1.lexer.position.val) (OuterLoopInv text)
  · rintro ⟨sec', items', ends'⟩ hi
    simp only [Aeneas.Std.uncurry_apply_pair]
    apply WP.spec_mono (read_outer_body_spec text ha sec' items' ends' hi)
    intro r hr
    cases r <;> exact hr
  · exact hinv

/-- The section `Section::new` makes of the outer rules holds no item. -/
theorem section_new_rel (T : List Nat) :
    onion.rules.Section.new outerRules ⦃ sec => SecRel T sec [] ⦄ := by
  unfold onion.rules.Section.new
  simp only [WP.spec_ok]
  refine ⟨rfl, fun i hi => ⟨by simp [outerCount], ?_, ?_⟩⟩
  · simp [outerCount, Std.Array.repeat, List.getElem?_replicate]
    interval_cases i <;> rfl
  · simp [outerItem, Std.Array.repeat, List.getElem?_replicate]
    interval_cases i <;> rfl

/-- `read_outer` from an empty section: an accepted document's items are the model's, meet the
outer rules, fill the section, and run from the first returned item to the last. -/
theorem read_outer_spec (text : Str) (ha : asciiBounded (nats (sv text)))
    (sec : onion.rules.Section 6#usize) (hs : SecRel (nats (sv text)) sec []) :
    onion.desc.read_outer text sec ⦃ y => ∀ ends, y.1 = .Ok ends → ∃ its,
      items (nats (sv text)) = .ok its ∧ outerItemsOk (nats (sv text)) its ∧
      SecRel (nats (sv text)) y.2 its ∧ EndsOf text ends its ⦄ := by
  unfold onion.desc.read_outer
  step with items_new_spec text as ⟨r, hr⟩
  cases hrf : textRefusal (nats (sv text)) with
  | some e =>
    rw [hrf] at hr
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok]
  | none =>
    rw [hrf] at hr
    obtain ⟨it, rfl, hf, ht, hp, hI⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hinv : OuterLoopInv text (sec, it, none) := by
      refine ⟨ht, hI, hf, [], hs, by simp, ?_, rfl⟩
      dsimp only
      rw [hp]
      cases itemsFrom (nats (sv text)) 0 <;> rfl
    apply WP.spec_mono (read_outer_loop_spec text ha sec it none hinv)
    intro y hy ends' he
    obtain ⟨its, h0, hok, hs', he'⟩ := hy ends' he
    refine ⟨its, ?_, hok, hs', he'⟩
    unfold items; rw [hrf]; exact h0

/-! ## `Outer::parse` -/

theorem hs_kw_val : nats (sv onion.desc.HS_DESCRIPTOR_KEYWORD) = ascii "hs-descriptor" := by
  unfold onion.desc.HS_DESCRIPTOR_KEYWORD sv toStr; rw [Slice.from_val]; decide +kernel

theorem sig_kw_val : nats (sv onion.desc.SIGNATURE_KEYWORD) = ascii "signature" := by
  unfold onion.desc.SIGNATURE_KEYWORD sv toStr; rw [Slice.from_val]; decide +kernel

/-- The item a section slot holds is the document's item with that keyword. -/
theorem firsts_item (T : List Nat) (sec : onion.rules.Section 6#usize) (its : List Item)
    (hs : SecRel T sec its) (k : Nat) (hk : k < 6) (it : onion.rules.Item)
    (h : sec.firsts.val[k]? = some (some it)) : outerItem T its k = some (itemOf it) := by
  have := (hs.2 k hk).2.2
  rw [h] at this
  simpa using this.symm

theorem kw_of_ok (text : Str) (x : onion.rules.Item) (s : Str) (hk : KwOk text x)
    (h : onion.rules.Item.impl.keyword x text = ok s) : nats (sv s) = (itemOf x).kw (nats (sv text)) := by
  obtain ⟨s', h', hv⟩ := hk
  rw [h, ok.injEq] at h'; rw [← h'] at hv; exact hv

/-- What `Outer::parse` accepts (rend-spec-v3 section 2.4): the model's items, which meet the
outer rules; the first is `hs-descriptor` and the last `signature`; the signed text runs from the
first keyword to the last; and the fields `fields_ok` states are those of the items with their
keywords. -/
theorem parse_ok (text : Str) (ha : asciiBounded (nats (sv text))) (o : onion.desc.Outer)
    (h : onion.desc.Outer.parse text = ok (.Ok o)) :
    ∃ its f l, items (nats (sv text)) = .ok its ∧ outerItemsOk (nats (sv text)) its ∧
    its.head? = some f ∧ its.getLast? = some l ∧
    f.kw (nats (sv text)) = ascii "hs-descriptor" ∧ l.kw (nats (sv text)) = ascii "signature" ∧
    nats (sv o.signed) = slice (nats (sv text)) f.keyword.start l.keyword.start ∧
    (∃ it, outerItem (nats (sv text)) its 0 = some it ∧
      it.arg (nats (sv text)) 0 = some (ascii "3")) ∧
    (∃ it w, outerItem (nats (sv text)) its 1 = some it ∧ it.arg (nats (sv text)) 0 = some w ∧
      parseUnsigned w = some o.lifetime_minutes.val) ∧
    30 ≤ o.lifetime_minutes.val ∧ o.lifetime_minutes.val ≤ 720 ∧
    (∃ e, Spec.Cert.parseEd (nats o.cert.val) = .ok e ∧
      e.certType = AnonRpcTor.Proofs.Cert.typeNum .BlindedIdVSigning ∧ e.keyType = 1 ∧
      e.signedWith = some (nats o.blinded_key.val) ∧ e.certified = nats o.signing_key.val) ∧
    (∃ it w, outerItem (nats (sv text)) its 3 = some it ∧ it.arg (nats (sv text)) 0 = some w ∧
      parseUnsigned w = some o.revision.val) ∧
    (∃ it obj d t, outerItem (nats (sv text)) its 4 = some (itemOf it) ∧ it.object = some obj ∧
      onion.rules.Span.of obj.data text = ok d ∧
      _root_.ct_base64.Encodes .Standard o.superencrypted.val (withoutNewlines d).val ∧
      onion.rules.Span.of obj.tag text = ok t ∧ nats (sv t) = nats (sv onion.desc.MESSAGE_TAG)) ∧
    (∃ it w, outerItem (nats (sv text)) its 5 = some it ∧
      it.arg (nats (sv text)) 0 = some (nats (sv w)) ∧
      _root_.ct_base64.EncodesEither o.signature.val w.val) := by
  unfold onion.desc.Outer.parse at h
  rw [outer_rules_eq, bind_ok] at h
  obtain ⟨sec0, hsec0, h⟩ := bind_ok_inv h
  have hs0 := of_spec (section_new_rel (nats (sv text))) hsec0
  obtain ⟨⟨r, sec1⟩, hro, h⟩ := bind_ok_inv h
  have hread := of_spec (read_outer_spec text ha sec0 hs0) hro
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
  rcases r with ends | e
  rotate_left
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  simp only at h
  obtain ⟨its, hits, hok, hs1, hends⟩ := hread ends rfl
  cases ends with
  | none => simp at h
  | some pr =>
  obtain ⟨fi, la⟩ := pr
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hhead, hlast, hkf, hkl⟩ := hends
  obtain ⟨s, hs, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases b
  rotate_left
  · simp at h
  simp only [Bool.false_eq_true, if_false] at h
  obtain ⟨s1, hs1k, h⟩ := bind_ok_inv h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  cases b1
  rotate_left
  · simp at h
  simp only [Bool.false_eq_true, if_false] at h
  obtain ⟨ri, _, h⟩ := bind_ok_inv h
  obtain ⟨o2, _, h⟩ := bind_ok_inv h
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
  obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv h
  rcases r1 with v1 | e1
  rotate_left
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
    subst hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
  subst hcf1
  simp only at h
  rw [AnonRpcTor.Proofs.Dir.as_bytes_bind] at h
  obtain ⟨b2, _, h⟩ := bind_ok_inv h
  cases b2
  rotate_left
  · simp at h
  simp only [Bool.false_eq_true, if_false] at h
  obtain ⟨o3, ho3, h⟩ := bind_ok_inv h
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
  obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv h
  rcases r2 with v2 | e2
  rotate_left
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
    subst hcf2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
  subst hcf2
  simp only at h
  have hv2 := ok_or_ok o3 _ v2 hr2
  rw [hv2] at ho3
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr]
    at ho3
  unfold core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get at ho3
  split at ho3
  rotate_left
  · simp at ho3
  simp only [ok.injEq, Option.some.injEq] at ho3
  obtain ⟨hsg, hf0, hf1, hl, hlo, hcert, hf3, hf4, hf5⟩ := fields_ok text sec1 v2 o ha h
  have hfk : (itemOf fi).kw (nats (sv text)) = ascii "hs-descriptor" := by
    rw [← kw_of_ok text fi s hkf hs, str_ne_false _ _ hb, hs_kw_val]
  have hlk : (itemOf la).kw (nats (sv text)) = ascii "signature" := by
    rw [← kw_of_ok text la s1 hkl hs1k, str_ne_false _ _ hb1, sig_kw_val]
  refine ⟨its, itemOf fi, itemOf la, hits, hok, hhead, hlast, hfk, hlk, ?_, ?_, ?_,
    hl, hlo, hcert, ?_, ?_, ?_⟩
  · rw [hsg, ← ho3, nats_strRange]; rfl
  · obtain ⟨it, h1, h2⟩ := hf0
    exact ⟨_, firsts_item _ _ _ hs1 0 (by omega) it h1, h2⟩
  · obtain ⟨it, w, h1, h2, h3⟩ := hf1
    exact ⟨_, w, firsts_item _ _ _ hs1 1 (by omega) it h1, h2, h3⟩
  · obtain ⟨it, w, h1, h2, h3⟩ := hf3
    exact ⟨_, w, firsts_item _ _ _ hs1 3 (by omega) it h1, h2, h3⟩
  · obtain ⟨it, ob, d, t, h1, h2⟩ := hf4
    exact ⟨it, ob, d, t, firsts_item _ _ _ hs1 4 (by omega) it h1, h2⟩
  · obtain ⟨it, w, h1, h2, h3⟩ := hf5
    exact ⟨_, w, firsts_item _ _ _ hs1 5 (by omega) it h1, h2, h3⟩

end AnonRpcTor.Proofs.OnionNetdoc
