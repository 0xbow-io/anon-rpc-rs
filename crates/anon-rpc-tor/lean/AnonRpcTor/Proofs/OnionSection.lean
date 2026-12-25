/-
`outer_index`, `Rule::check`, `Section` and `read_outer` (`src/onion/desc.rs`, `src/onion/rules.rs`)
against `Spec.OnionNetdoc.outerItemsOk`: the outer document's reader accepts a text only when its
items meet section 2.4's rules, and keeps the item with each keyword.
-/
import AnonRpcTor.Proofs.OnionFields
import AnonRpcTor.Spec.OnionOuterDoc
import CtBase64.Proofs.Decoding

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionNetdoc

open AnonRpcTor.Spec.OnionNetdoc
open AnonRpcTor.Spec.Netdoc (ascii asciiBounded)
open AnonRpcTor.Proofs.Lexer (sv Inv)

set_option linter.unusedSimpArgs false

theorem str_eq_nats (a b : Str) :
    Str.Insts.CoreCmpPartialEqStr.eq a b = ok (decide (nats (sv a) = nats (sv b))) := by
  unfold Str.Insts.CoreCmpPartialEqStr.eq
  congr 2
  exact propext (AnonRpcTor.Proofs.Lexer.nats_inj' (l := a.val) (m := b.val)).symm

theorem kw0 : nats (sv (toStr "hs-descriptor")) = ascii "hs-descriptor" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel
theorem kw1 : nats (sv (toStr "descriptor-lifetime")) = ascii "descriptor-lifetime" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel
theorem kw2 : nats (sv (toStr "descriptor-signing-key-cert")) =
    ascii "descriptor-signing-key-cert" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel
theorem kw3 : nats (sv (toStr "revision-counter")) = ascii "revision-counter" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel
theorem kw4 : nats (sv (toStr "superencrypted")) = ascii "superencrypted" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel
theorem kw5 : nats (sv (toStr "signature")) = ascii "signature" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel

/-- `outer_index`: the keyword's position among the six. -/
@[step] theorem outer_index_spec (s : Str) :
    onion.desc.outer_index s ⦃ o => o.map (·.val) = outerIndex (nats (sv s)) ∧
      ∀ i ∈ o, i.val < 6 ⦄ := by
  unfold onion.desc.outer_index
  simp only [str_eq_nats, kw0, kw1, kw2, kw3, kw4, kw5, bind_ok]
  unfold outerIndex outerKeywords
  by_cases h0 : nats (sv s) = ascii "hs-descriptor"
  · simp [h0, onion.desc.HS_DESCRIPTOR, List.findIdx?_cons]
  by_cases h1 : nats (sv s) = ascii "descriptor-lifetime"
  · simp +decide [h1, onion.desc.DESCRIPTOR_LIFETIME, List.findIdx?_cons]
  by_cases h2 : nats (sv s) = ascii "descriptor-signing-key-cert"
  · simp +decide [h2, onion.desc.SIGNING_KEY_CERT, List.findIdx?_cons]
  by_cases h3 : nats (sv s) = ascii "revision-counter"
  · simp +decide [h3, onion.desc.REVISION_COUNTER, List.findIdx?_cons]
  by_cases h4 : nats (sv s) = ascii "superencrypted"
  · simp +decide [h4, onion.desc.SUPERENCRYPTED, List.findIdx?_cons]
  by_cases h5 : nats (sv s) = ascii "signature"
  · simp +decide [h5, onion.desc.SIGNATURE, List.findIdx?_cons]
  have g0 := Ne.symm h0
  have g1 := Ne.symm h1
  have g2 := Ne.symm h2
  have g3 := Ne.symm h3
  have g4 := Ne.symm h4
  have g5 := Ne.symm h5
  simp [h0, h1, h2, h3, h4, h5, g0, g1, g2, g3, g4, g5, List.findIdx?_cons]

theorem spec_pair {α β γ : Type} {x : α} {y : β} {f : α → β → Result γ} {P : γ → Prop}
    (h : (f x y) ⦃ P ⦄) : (match (x, y) with | (a, b) => f a b) ⦃ P ⦄ := h

theorem spec_bind_ok {α β : Type} {x : α} {f : α → Result β} {P : β → Prop}
    (h : (f x) ⦃ P ⦄) : (ok x >>= f) ⦃ P ⦄ := by simpa using h

/-- The rule of the outer item at `i`. -/
def outerRule (i : Nat) : onion.rules.Rule :=
  if outerHasObject i then
    { required := true, «repeat» := false, args_min := 0#usize, object := .Required }
  else { required := true, «repeat» := false, args_min := 1#usize, object := .Forbidden }

def outerRules : Std.Array onion.rules.Rule 6#usize :=
  Std.Array.make 6#usize [outerRule 0, outerRule 1, outerRule 2, outerRule 3, outerRule 4, outerRule 5]

theorem outer_rules_eq : onion.desc.OUTER_RULES = ok outerRules := by
  unfold onion.desc.OUTER_RULES
  simp [onion.rules.Rule.new, onion.rules.Rule.impl.required, onion.rules.Rule.impl.args_min,
    onion.rules.Rule.impl.object, outerRules, outerRule, outerHasObject]

theorem outerRules_get (i : Nat) (hi : i < 6) : outerRules.val[i]? = some (outerRule i) := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl

/-- `Rule::check` of an outer rule: the item has its argument and no object, or its object. -/
@[step] theorem rule_check_spec (i : Nat) (text : Str) (it : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) :
    onion.rules.Rule.check (outerRule i) text it ⦃ r => r = .Ok () →
      (if outerHasObject i then it.object.isSome
        else ((itemOf it).arg (nats (sv text)) 0).isSome && it.object.isNone) = true ⦄ := by
  unfold onion.rules.Rule.check outerRule
  by_cases ho : outerHasObject i = true
  · simp only [ho, if_true]
    rw [if_neg (by simp)]
    cases hob : it.object with
    | none => simp [WP.spec_ok]
    | some o => simp [WP.spec_ok]
  · simp only [ho, if_false, Bool.false_eq_true]
    rw [if_pos (by simp)]
    step as ⟨i0, hi0⟩
    step with item_arg_spec it text i0 ha as ⟨o, ho'⟩
    have hi0' : i0.val = 0 := by simpa using hi0
    rw [hi0'] at ho'
    cases o with
    | none => simp [WP.spec_ok]
    | some w =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
      split at ho'
      · cases hob : it.object with
        | none =>
          simp only [hob, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
            if_false, WP.spec_ok]
          intro _
          rw [← ho']
          simp
        | some ob => simp [hob, WP.spec_ok]
      · simp at ho'

/-- The section after the items `pre`: the outer rules, and for each of the six keywords whether
it was seen, once at most, and its item. -/
def SecRel (T : List Nat) (sec : onion.rules.Section 6#usize) (pre : List Item) : Prop :=
  sec.rules = outerRules ∧ ∀ i < 6, outerCount T pre i ≤ 1 ∧
    sec.seen.val[i]? = some (decide (outerCount T pre i = 1)) ∧
    sec.firsts.val[i]?.map (Option.map itemOf) = some (outerItem T pre i)

theorem outerCount_append (T : List Nat) (pre : List Item) (it : Item) (j : Nat) :
    outerCount T (pre ++ [it]) j =
      outerCount T pre j + (if outerIndex (it.kw T) = some j then 1 else 0) := by
  unfold outerCount
  rw [List.filter_append, List.length_append]
  by_cases h : outerIndex (it.kw T) = some j <;> simp [h]

theorem outerItem_append (T : List Nat) (pre : List Item) (it : Item) (j : Nat) :
    outerItem T (pre ++ [it]) j =
      (outerItem T pre j).or (if outerIndex (it.kw T) = some j then some it else none) := by
  unfold outerItem
  rw [List.find?_append]
  by_cases h : outerIndex (it.kw T) = some j <;> simp [h]

theorem outerItem_none (T : List Nat) (pre : List Item) (j : Nat) (h : outerCount T pre j = 0) :
    outerItem T pre j = none := by
  unfold outerItem outerCount at *
  rw [List.find?_eq_none]
  intro x hx hp
  have : x ∈ pre.filter (fun it => outerIndex (it.kw T) == some j) := List.mem_filter.mpr ⟨hx, hp⟩
  rw [List.length_eq_zero_iff] at h
  rw [h] at this
  simp at this

/-- An item with no outer keyword leaves the section as it was. -/
theorem secRel_other (T : List Nat) (sec : onion.rules.Section 6#usize) (pre : List Item)
    (it : Item) (hs : SecRel T sec pre) (hn : outerIndex (it.kw T) = none) :
    SecRel T sec (pre ++ [it]) := by
  refine ⟨hs.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs.2 i hi
  rw [outerCount_append, outerItem_append, hn]
  simp only [reduceCtorEq, if_false, Nat.add_zero, Option.or_none]
  exact ⟨h1, h2, h3⟩

theorem lift_to_slice {α : Type} {n : Std.Usize} (a : Std.Array α n) :
    lift (Std.Array.to_slice a) = ok a.to_slice := rfl

@[step] theorem get_mut_usize_spec {T : Type} (sl : Slice T) (i : Std.Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) sl i
      ⦃ (o : Option T) (g : Option T → Slice T) => o = sl[i]? ∧ g = sl.set_opt i ⦄ := by
  simp [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get_mut, WP.spec_ok]

theorem slice_eq_of_val {T : Type} {a b : Slice T} (h : a.val = b.val) : a = b := Slice.ext a b h

theorem list_set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons h t ih =>
    cases i with
    | zero => simp [List.set_opt]
    | succ k => simp [List.set_opt, ih]

theorem from_slice_set {α : Type} {n : Std.Usize} (a : Std.Array α n) (i : Std.Usize) (x : α) :
    (a.from_slice (a.to_slice.set_opt i (some x))).val = a.val.set i.val x := by
  rw [Std.Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, List.length_set_opt])]
  rw [Slice.set_opt_val_eq, Std.Array.val_to_slice, list_set_opt_some]

/-- `Section::add` of an item with its keyword's position: when it accepts, the item meets its
rule and the section is that of the items with it. -/
@[step] theorem section_add_spec (text : Str) (ha : asciiBounded (nats (sv text)))
    (sec : onion.rules.Section 6#usize) (pre : List Item) (hs : SecRel (nats (sv text)) sec pre)
    (it : onion.rules.Item) (s : Str) (hkw : onion.rules.Item.impl.keyword it text = ok s)
    (hs' : nats (sv s) = (itemOf it).kw (nats (sv text))) (idx : Option Std.Usize)
    (hidx : idx.map (·.val) = outerIndex (nats (sv s))) (hidx6 : ∀ i ∈ idx, i.val < 6) :
    onion.rules.Section.add sec text idx false it ⦃ p => p.1 = .Ok () →
      outerItemOk (nats (sv text)) (itemOf it) = true ∧
        SecRel (nats (sv text)) p.2 (pre ++ [itemOf it]) ⦄ := by
  unfold onion.rules.Section.add
  rw [hs'] at hidx
  cases idx with
  | none =>
    simp only [Option.map_none] at hidx
    rw [hkw, bind_ok]
    obtain ⟨bs, hb, hbv⟩ := as_bytes_ex s
    rw [hb, bind_ok]
    simp only [core.slice.Slice.first, core.option.OptionShared0T.copied, bind_ok, opt_eq]
    have hhead : (bs.val.head?.map (·.val)) = ((itemOf it).kw (nats (sv text))).head? := by
      rw [← hs', hbv]; simp [nats, List.head?_map]
    by_cases h64 : bs.val.head? = some 64#u8
    · rw [if_pos (by simpa using h64), WP.spec_ok]
      intro h; cases h
    · rw [if_neg (by simpa using h64), if_neg (by simp)]
      have hok : outerItemOk (nats (sv text)) (itemOf it) = true := by
        unfold outerItemOk
        rw [← hidx]
        simp only [bne_iff_ne, ne_eq]
        rw [← hhead]
        intro e
        apply h64
        cases hh : bs.val.head? with
        | none => rw [hh] at e; simp at e
        | some x =>
          rw [hh] at e
          simp only [Option.map_some, Option.some.injEq] at e
          have hx : x.val = (64#u8).val := by rw [e]; decide
          rw [UScalar.eq_of_val_eq hx]
      have hrel := secRel_other _ sec pre (itemOf it) hs hidx.symm
      cases hob : it.object with
      | none =>
        rw [WP.spec_ok]
        intro _; exact ⟨hok, hrel⟩
      | some ob =>
        simp only []
        rw [span_of_eq, bind_ok]
        unfold onion.rules.object_base64
        step with _root_.ct_base64.decode_spec as ⟨r, _hr⟩
        cases r with
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          rw [WP.spec_ok]
          intro _; exact ⟨hok, hrel⟩
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp only [bind_tc_ok, bind_ok, WP.spec_ok]
          intro h; cases h
  | some i =>
    obtain ⟨hru, hrel⟩ := hs
    have hi6 := hidx6 i rfl
    simp only [Option.map_some] at hidx
    obtain ⟨hc1, hseen, hfirst⟩ := hrel i.val hi6
    simp only [lift_to_slice, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.get, core.option.OptionShared0T.copied, hru]
    have g1 : (Std.Array.to_slice outerRules)[i]? = some (outerRule i.val) := by
      rw [← outerRules_get _ hi6]; rfl
    have g2 : (Std.Array.to_slice sec.seen)[i]? =
        some (decide (outerCount (nats (sv text)) pre i.val = 1)) := by
      rw [Slice.getElem?_Usize_eq, Std.Array.val_to_slice, hseen]
    rw [g1, g2]
    dsimp only
    by_cases hc : outerCount (nats (sv text)) pre i.val = 1
    · rw [if_pos (by simp [hc]), if_neg (by simp [outerRule]; split <;> simp), WP.spec_ok]
      intro h; cases h
    rw [if_neg (by simp [hc])]
    have hc0 : outerCount (nats (sv text)) pre i.val = 0 := by omega
    step with rule_check_spec i.val text it ha as ⟨r, hr⟩
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      simp only [bind_tc_ok, bind_ok, WP.spec_ok]
      intro h; cases h
    | Ok u =>
      have hck := hr rfl
      obtain ⟨f0, hf0⟩ : ∃ f, sec.firsts.val[i.val]? = some f := by
        cases h : sec.firsts.val[i.val]? with
        | none => rw [h] at hfirst; simp at hfirst
        | some f => exact ⟨f, rfl⟩
      have g4 : (Std.Array.to_slice sec.firsts)[i]? = some f0 := by
        rw [Slice.getElem?_Usize_eq, Std.Array.val_to_slice, hf0]
      have hnc : ¬ (decide (outerCount (nats (sv text)) pre i.val = 1) = true) := by simp [hc]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, if_neg hnc]
      step as ⟨s2, back, hs2, hback⟩
      step with get_mut_usize_spec as ⟨o3, gb, ho3, hgb⟩
      have e2 : s2 = sec.seen.to_slice := slice_eq_of_val (by rw [hs2]; simp)
      subst e2 ho3 hgb hback
      rw [g2]
      simp only []
      step as ⟨s3, back1, hs3, hback1⟩
      step with get_mut_usize_spec as ⟨o4, gb1, ho4, hgb1⟩
      have e3 : s3 = sec.firsts.to_slice := slice_eq_of_val (by rw [hs3]; simp)
      subst e3 ho4 hgb1 hback1
      rw [g4]
      simp only [WP.spec_ok]
      intro _
      have hok : outerItemOk (nats (sv text)) (itemOf it) = true := by
        unfold outerItemOk
        rw [← hidx]
        simpa [itemOf] using hck
      refine ⟨hok, rfl, fun j hj => ?_⟩
      have hsl : (Std.Array.to_slice sec.seen).val.length = 6 := by simp
      have hfl : (Std.Array.to_slice sec.firsts).val.length = 6 := by simp
      rw [outerCount_append, outerItem_append, ← hidx]
      rw [from_slice_set, from_slice_set]
      by_cases hji : j = i.val
      · subst hji
        rw [hc0, outerItem_none _ _ _ hc0]
        have h6s : i.val < sec.seen.val.length := by simp; omega
        have h6f : i.val < sec.firsts.val.length := by simp; omega
        simp [List.getElem?_set_self h6s, List.getElem?_set_self h6f, outerItem_none _ _ _ hc0]
      · obtain ⟨hj1, hj2, hj3⟩ := hrel j hj
        have hne : ¬ (some i.val = some j) := by simp; omega
        simp only [hne, if_false, Nat.add_zero, Option.or_none]
        refine ⟨hj1, ?_, ?_⟩
        · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hj2
        · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hj3

end AnonRpcTor.Proofs.OnionNetdoc
