/-
`middle_index`, `MIDDLE_RULES`, `read_middle` and `Middle::parse` (`src/onion/desc.rs`) against
rend-spec-v3 section 2.5.1.2 (`Spec.OnionNetdoc.middleItemsOk`): the first layer's plaintext
`Middle::parse` accepts has the model's items, which meet the section's rules; its auth type is
the first `desc-auth-type`'s `x25519`, its ephemeral key the first `desc-auth-ephemeral-key`'s
base64, its every `auth-client` has three base64 arguments of 8, 16 and 16 bytes, and its
`encrypted` bytes are the base64 of the first `encrypted` item's `MESSAGE` object.
-/
import AnonRpcTor.Proofs.OnionParse
import AnonRpcTor.Spec.OnionMiddleDoc

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionNetdoc

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionNetdoc
open AnonRpcTor.Spec.Netdoc (ascii asciiBounded)
open AnonRpcTor.Proofs.Lexer (sv Inv)
open AnonRpcTor.Proofs.OnionCertified (bind_ok_inv of_spec)

set_option linter.unusedSimpArgs false

/-! ## `middle_index` -/

theorem mkw0 : nats (sv (toStr "desc-auth-type")) = ascii "desc-auth-type" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel
theorem mkw1 : nats (sv (toStr "desc-auth-ephemeral-key")) = ascii "desc-auth-ephemeral-key" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel
theorem mkw2 : nats (sv (toStr "auth-client")) = ascii "auth-client" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel
theorem mkw3 : nats (sv (toStr "encrypted")) = ascii "encrypted" := by
  unfold sv toStr; rw [Slice.from_val]; decide +kernel

/-- `middle_index`: the keyword's position among the four. -/
@[step] theorem middle_index_spec (s : Str) :
    onion.desc.middle_index s ⦃ o => o.map (·.val) = middleIndex (nats (sv s)) ∧
      ∀ i ∈ o, i.val < 4 ⦄ := by
  unfold onion.desc.middle_index
  simp only [str_eq_nats, mkw0, mkw1, mkw2, mkw3, bind_ok]
  unfold middleIndex middleKeywords
  by_cases h0 : nats (sv s) = ascii "desc-auth-type"
  · simp [h0, onion.desc.DESC_AUTH_TYPE, List.findIdx?_cons]
  by_cases h1 : nats (sv s) = ascii "desc-auth-ephemeral-key"
  · simp +decide [h1, onion.desc.DESC_AUTH_EPHEMERAL_KEY, List.findIdx?_cons]
  by_cases h2 : nats (sv s) = ascii "auth-client"
  · simp +decide [h2, onion.desc.AUTH_CLIENT, List.findIdx?_cons]
  by_cases h3 : nats (sv s) = ascii "encrypted"
  · simp +decide [h3, onion.desc.ENCRYPTED, List.findIdx?_cons]
  have g0 := Ne.symm h0
  have g1 := Ne.symm h1
  have g2 := Ne.symm h2
  have g3 := Ne.symm h3
  simp [h0, h1, h2, h3, g0, g1, g2, g3, List.findIdx?_cons]

/-! ## The rules -/

/-- The rule of the first-layer item at `i`. -/
def middleRule (i : Nat) : onion.rules.Rule :=
  if i = 2 then { required := true, «repeat» := true, args_min := 3#usize, object := .Forbidden }
  else if i = 3 then
    { required := true, «repeat» := false, args_min := 0#usize, object := .Required }
  else { required := true, «repeat» := false, args_min := 1#usize, object := .Forbidden }

def middleRules : Std.Array onion.rules.Rule 4#usize :=
  Std.Array.make 4#usize [middleRule 0, middleRule 1, middleRule 2, middleRule 3]

theorem middle_rules_eq : onion.desc.MIDDLE_RULES = ok middleRules := by
  unfold onion.desc.MIDDLE_RULES
  simp [onion.rules.Rule.new, onion.rules.Rule.impl.required, onion.rules.Rule.impl.args_min,
    onion.rules.Rule.impl.object, onion.rules.Rule.impl.repeat, middleRules, middleRule]

theorem middleRules_get (i : Nat) (hi : i < 4) : middleRules.val[i]? = some (middleRule i) := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- What the rule at `i` asks of an item. -/
def middleRuleOk (T : List Nat) (i : Nat) (it : Item) : Bool :=
  if i == 3 then it.object.isSome else (it.arg T (middleArgs i - 1)).isSome && it.object.isNone

theorem check_forbidden (n : Nat) (am : Std.Usize) (ham : am.val = n + 1) (rep : Bool)
    (text : Str) (it : onion.rules.Item) (ha : asciiBounded (nats (sv text))) :
    onion.rules.Rule.check
      { required := true, «repeat» := rep, args_min := am, object := .Forbidden } text it
      ⦃ r => r = .Ok () →
        (((itemOf it).arg (nats (sv text)) n).isSome && (itemOf it).object.isNone) = true ⦄ := by
  unfold onion.rules.Rule.check
  simp only []
  rw [if_pos (by scalar_tac)]
  step as ⟨i0, hi0⟩
  step with item_arg_spec it text i0 ha as ⟨o, ho'⟩
  have hi0' : i0.val = n := by scalar_tac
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
        simp [itemOf, hob]
      | some ob => simp [hob, WP.spec_ok]
    · simp at ho'

theorem check_required (text : Str) (it : onion.rules.Item) :
    onion.rules.Rule.check
      { required := true, «repeat» := false, args_min := 0#usize, object := .Required } text it
      ⦃ r => r = .Ok () → (itemOf it).object.isSome = true ⦄ := by
  unfold onion.rules.Rule.check
  simp only []
  rw [if_neg (by scalar_tac)]
  cases hob : it.object <;> simp [hob, itemOf, WP.spec_ok, core.option.Option.is_some]

/-- `Rule::check` of a first-layer rule. -/
@[step] theorem middle_rule_check_spec (i : Nat) (hi : i < 4) (text : Str) (it : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) :
    onion.rules.Rule.check (middleRule i) text it ⦃ r => r = .Ok () →
      middleRuleOk (nats (sv text)) i (itemOf it) = true ⦄ := by
  match i, hi with
  | 0, _ => simpa [middleRule, middleRuleOk, middleArgs] using
      check_forbidden 0 1#usize rfl false text it ha
  | 1, _ => simpa [middleRule, middleRuleOk, middleArgs] using
      check_forbidden 0 1#usize rfl false text it ha
  | 2, _ => simpa [middleRule, middleRuleOk, middleArgs] using
      check_forbidden 2 3#usize rfl true text it ha
  | 3, _ => simpa [middleRule, middleRuleOk, middleArgs] using check_required text it

/-! ## The section -/

/-- The section after the items `pre`: the first layer's rules, and for each of the four keywords
whether it was seen, once at most but for `auth-client`, and its first item. -/
def SecRelM (T : List Nat) (sec : onion.rules.Section 4#usize) (pre : List Item) : Prop :=
  sec.rules = middleRules ∧ ∀ i < 4, (i ≠ 2 → middleCount T pre i ≤ 1) ∧
    sec.seen.val[i]? = some (decide (0 < middleCount T pre i)) ∧
    sec.firsts.val[i]?.map (Option.map itemOf) = some (middleItem T pre i)

theorem middleCount_append (T : List Nat) (pre : List Item) (it : Item) (j : Nat) :
    middleCount T (pre ++ [it]) j =
      middleCount T pre j + (if middleIndex (it.kw T) = some j then 1 else 0) := by
  unfold middleCount
  rw [List.filter_append, List.length_append]
  by_cases h : middleIndex (it.kw T) = some j <;> simp [h]

theorem middleItem_append (T : List Nat) (pre : List Item) (it : Item) (j : Nat) :
    middleItem T (pre ++ [it]) j =
      (middleItem T pre j).or (if middleIndex (it.kw T) = some j then some it else none) := by
  unfold middleItem
  rw [List.find?_append]
  by_cases h : middleIndex (it.kw T) = some j <;> simp [h]

theorem middleItem_none (T : List Nat) (pre : List Item) (j : Nat) (h : middleCount T pre j = 0) :
    middleItem T pre j = none := by
  unfold middleItem middleCount at *
  rw [List.find?_eq_none]
  intro x hx hp
  have : x ∈ pre.filter (fun it => middleIndex (it.kw T) == some j) :=
    List.mem_filter.mpr ⟨hx, hp⟩
  rw [List.length_eq_zero_iff] at h
  rw [h] at this
  simp at this

theorem middleItem_isSome (T : List Nat) (pre : List Item) (j : Nat)
    (h : 0 < middleCount T pre j) : (middleItem T pre j).isSome = true := by
  unfold middleItem middleCount at *
  rw [List.find?_isSome]
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hx
  exact ⟨x, hm, hp⟩

/-- An item with no first-layer keyword leaves the section as it was. -/
theorem secRelM_other (T : List Nat) (sec : onion.rules.Section 4#usize) (pre : List Item)
    (it : Item) (hs : SecRelM T sec pre) (hn : middleIndex (it.kw T) = none) :
    SecRelM T sec (pre ++ [it]) := by
  refine ⟨hs.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs.2 i hi
  rw [middleCount_append, middleItem_append, hn]
  simp only [reduceCtorEq, if_false, Nat.add_zero, Option.or_none]
  exact ⟨h1, h2, h3⟩

/-- `Section::add` of an item with its keyword's position: when it accepts, the item meets its
rule and the section is that of the items with it. -/
@[step] theorem middle_section_add_spec (text : Str) (ha : asciiBounded (nats (sv text)))
    (sec : onion.rules.Section 4#usize) (pre : List Item) (hs : SecRelM (nats (sv text)) sec pre)
    (it : onion.rules.Item) (s : Str) (hkw : onion.rules.Item.impl.keyword it text = ok s)
    (hs' : nats (sv s) = (itemOf it).kw (nats (sv text))) (idx : Option Std.Usize)
    (hidx : idx.map (·.val) = middleIndex (nats (sv s))) (hidx4 : ∀ i ∈ idx, i.val < 4) :
    onion.rules.Section.add sec text idx false it ⦃ p => p.1 = .Ok () →
      middleItemOk (nats (sv text)) (itemOf it) = true ∧
        SecRelM (nats (sv text)) p.2 (pre ++ [itemOf it]) ⦄ := by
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
      have hok : middleItemOk (nats (sv text)) (itemOf it) = true := by
        unfold middleItemOk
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
      have hrel := secRelM_other _ sec pre (itemOf it) hs hidx.symm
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
    have hi4 := hidx4 i rfl
    simp only [Option.map_some] at hidx
    obtain ⟨hc1, hseen, hfirst⟩ := hrel i.val hi4
    simp only [lift_to_slice, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.get, core.option.OptionShared0T.copied, hru]
    have g1 : (Std.Array.to_slice middleRules)[i]? = some (middleRule i.val) := by
      rw [← middleRules_get _ hi4]; rfl
    have g2 : (Std.Array.to_slice sec.seen)[i]? =
        some (decide (0 < middleCount (nats (sv text)) pre i.val)) := by
      rw [Slice.getElem?_Usize_eq, Std.Array.val_to_slice, hseen]
    rw [g1, g2]
    dsimp only
    have hok_of : middleRuleOk (nats (sv text)) i.val (itemOf it) = true →
        middleItemOk (nats (sv text)) (itemOf it) = true := by
      intro h; unfold middleItemOk; rw [← hidx]; exact h
    by_cases hc : 0 < middleCount (nats (sv text)) pre i.val
    · rw [if_pos (by simp [hc])]
      by_cases h2 : i.val = 2
      · -- `auth-client` repeats: the section is kept.
        have hrep : (middleRule i.val).repeat = true := by simp [middleRule, h2]
        rw [if_pos hrep]
        step with middle_rule_check_spec i.val hi4 text it ha as ⟨r, hr⟩
        cases r with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp only [bind_tc_ok, bind_ok, WP.spec_ok]
          intro h; cases h
        | Ok u =>
          have hck := hr rfl
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            if_pos (show decide (0 < middleCount (nats (sv text)) pre i.val) = true by simp [hc]),
            WP.spec_ok]
          intro _
          refine ⟨hok_of hck, hru, fun j hj => ?_⟩
          obtain ⟨hj1, hj2, hj3⟩ := hrel j hj
          rw [middleCount_append, middleItem_append, ← hidx]
          by_cases hji : j = i.val
          · subst hji
            have hsm := middleItem_isSome _ _ _ hc
            obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsm
            refine ⟨fun h => absurd h2 h, ?_, ?_⟩
            · rw [hj2]; simp; omega
            · rw [hj3, hm]; simp
          · have hne : ¬ (some i.val = some j) := by simp; omega
            simp only [hne, if_false, Nat.add_zero, Option.or_none]
            exact ⟨hj1, hj2, hj3⟩
      · have hc1' := hc1 h2
        have hrep : (middleRule i.val).repeat = false := by
          simp only [middleRule, h2, if_false]; split <;> rfl
        rw [if_neg (by simp [hrep]), WP.spec_ok]
        intro h; cases h
    rw [if_neg (by simp [hc])]
    have hc0 : middleCount (nats (sv text)) pre i.val = 0 := by omega
    step with middle_rule_check_spec i.val hi4 text it ha as ⟨r, hr⟩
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
      have hnc : ¬ (decide (0 < middleCount (nats (sv text)) pre i.val) = true) := by simp [hc]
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
      refine ⟨hok_of hck, rfl, fun j hj => ?_⟩
      rw [middleCount_append, middleItem_append, ← hidx]
      rw [from_slice_set, from_slice_set]
      by_cases hji : j = i.val
      · subst hji
        rw [hc0, middleItem_none _ _ _ hc0]
        have h4s : i.val < sec.seen.val.length := by simp; omega
        have h4f : i.val < sec.firsts.val.length := by simp; omega
        simp [List.getElem?_set_self h4s, List.getElem?_set_self h4f]
      · obtain ⟨hj1, hj2, hj3⟩ := hrel j hj
        have hne : ¬ (some i.val = some j) := by simp; omega
        simp only [hne, if_false, Nat.add_zero, Option.or_none]
        refine ⟨hj1, ?_, ?_⟩
        · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hj2
        · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hj3

theorem middleRule_required (i : Nat) : (middleRule i).required = true := by
  unfold middleRule; split
  · rfl
  · split <;> rfl

/-- A section that `finish` accepts has seen each of the four keywords. -/
theorem middle_section_finish_spec (T : List Nat) (sec : onion.rules.Section 4#usize)
    (pre : List Item) (hs : SecRelM T sec pre) :
    onion.rules.Section.finish sec ⦃ r => r = .Ok () → ∀ i < 4, 0 < middleCount T pre i ⦄ := by
  unfold onion.rules.Section.finish
  step with all_present_true sec.rules sec.seen as ⟨b, hp⟩
  cases b
  · simp [WP.spec_ok]
  simp only [if_true, WP.spec_ok]
  intro _ i hi
  obtain ⟨_, hseen, _⟩ := hs.2 i hi
  have hr : sec.rules.val[i]? = some (middleRule i) := by rw [hs.1]; exact middleRules_get i hi
  have := hp rfl i (by simpa using hi) _ hr (middleRule_required i)
  rw [hseen] at this
  simpa using this

/-- The section `Section::new` makes of the first layer's rules holds no item. -/
theorem middle_section_new_rel (T : List Nat) :
    onion.rules.Section.new middleRules ⦃ sec => SecRelM T sec [] ⦄ := by
  unfold onion.rules.Section.new
  simp only [WP.spec_ok]
  refine ⟨rfl, fun i hi => ⟨by simp [middleCount], ?_, ?_⟩⟩
  · simp [middleCount, Std.Array.repeat, List.getElem?_replicate]
    interval_cases i <;> rfl
  · simp [middleItem, Std.Array.repeat, List.getElem?_replicate]
    interval_cases i <;> rfl

/-! ## `auth-client` -/

/-- An `auth-client` item's three arguments are base64 of 8, 16 and 16 bytes: the client id, the
IV and the encrypted cookie. -/
def AuthOk (text : Str) (it : Item) : Prop :=
  ∃ w0 w1 w2 : Str, it.arg (nats (sv text)) 0 = some (nats (sv w0)) ∧
    it.arg (nats (sv text)) 1 = some (nats (sv w1)) ∧
    it.arg (nats (sv text)) 2 = some (nats (sv w2)) ∧
    (∃ a : Array Std.U8 8#usize, _root_.ct_base64.EncodesEither a.val w0.val) ∧
    (∃ a : Array Std.U8 16#usize, _root_.ct_base64.EncodesEither a.val w1.val) ∧
    (∃ a : Array Std.U8 16#usize, _root_.ct_base64.EncodesEither a.val w2.val)

theorem required_arg_ok' (it : onion.rules.Item) (text s : Str) (ha : asciiBounded (nats (sv text)))
    (k : Std.Usize) (h : onion.rules.Item.required_arg it text k = ok (.Ok s)) :
    (itemOf it).arg (nats (sv text)) k.val = some (nats (sv s)) := by
  unfold onion.rules.Item.required_arg at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  have hs := of_spec (item_arg_spec it text k ha) ho
  cases o with
  | none => simp [core.option.Option.ok_or] at h
  | some w =>
    simp only [core.option.Option.ok_or, ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    split at hs
    · simpa using hs.symm
    · simp at hs

set_option hygiene false in
/-- Step past one `?`: the call returned `Ok v`, since the whole returned `Ok`. -/
local macro "mcont " v:ident hv:ident : tactic => `(tactic| (
  obtain ⟨_r, $hv, h⟩ := bind_ok_inv h
  obtain ⟨_cf, _hcf, h⟩ := bind_ok_inv h
  rcases _r with $v:ident | _e
  rotate_left
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at _hcf
    subst _hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at _hcf
  subst _hcf
  simp only at h))

theorem auth_client_check_ok (text : Str) (ha : asciiBounded (nats (sv text)))
    (it : onion.rules.Item) (h : onion.desc.auth_client_check text it = ok (.Ok ())) :
    AuthOk text (itemOf it) := by
  unfold onion.desc.auth_client_check at h
  mcont w0 h0
  mcont a0 ha0
  mcont w1 h1
  mcont a1 ha1
  mcont w2 h2
  mcont a2 ha2
  exact ⟨w0, w1, w2, required_arg_ok' it text w0 ha _ h0, required_arg_ok' it text w1 ha _ h1,
    required_arg_ok' it text w2 ha _ h2, ⟨a0, b64_array_ok _ _ _ ha0⟩,
    ⟨a1, b64_array_ok _ _ _ ha1⟩, ⟨a2, b64_array_ok _ _ _ ha2⟩⟩

theorem b64_array_total (N : Std.Usize) (hN : 4 * ((N.val + 2) / 3) ≤ Usize.max) (t : Str) :
    onion.rules.b64_array N t ⦃ _ => True ⦄ := by
  unfold onion.rules.b64_array
  simp only [core.str.Str.len, bind_ok]
  obtain ⟨i1, hi1, hv1⟩ := AnonRpcTor.Proofs.Dir.spec_ok_exists (UScalar.div_ceil.spec (x := N)
    (y := onion.rules.B64_GROUP_BYTES) (by simp [onion.rules.B64_GROUP_BYTES]))
  simp only [core.num.Usize.div_ceil]
  rw [hi1, bind_ok]
  have h7 : i1.val = (N.val + 2) / 3 := by
    rw [hv1]; simp [onion.rules.B64_GROUP_BYTES, Nat.ceilDiv_eq_add_pred_div]
  obtain ⟨i2, hi2, _⟩ := AnonRpcTor.Proofs.Dir.spec_ok_exists
    (Usize.mul_spec (x := i1) (y := onion.rules.B64_GROUP_CHARS)
    (by simp [onion.rules.B64_GROUP_CHARS, h7]; omega))
  rw [hi2, bind_ok]
  split
  · simp [WP.spec_ok]
  · rw [AnonRpcTor.Proofs.Dir.as_bytes_bind]
    obtain ⟨r, hr, _⟩ := AnonRpcTor.Proofs.Dir.spec_ok_exists
      (_root_.ct_base64.decode_padding_optional_spec t)
    rw [hr, bind_ok]
    cases r with
    | Err _ => simp [WP.spec_ok]
    | Ok v =>
      simp only [Array.Insts.CoreConvertTryFromVecVec.try_from]
      split <;> simp [WP.spec_ok]

theorem spec_of_total {α : Type} {x : Result α} {P : α → Prop} (ht : x ⦃ _ => True ⦄)
    (hp : ∀ a, x = ok a → P a) : x ⦃ P ⦄ := by
  obtain ⟨a, ha, _⟩ := AnonRpcTor.Proofs.Dir.spec_ok_exists ht
  rw [ha, WP.spec_ok]; exact hp a ha

theorem required_arg_total (it : onion.rules.Item) (text : Str) (k : Std.Usize)
    (ha : asciiBounded (nats (sv text))) :
    onion.rules.Item.required_arg it text k ⦃ _ => True ⦄ := by
  unfold onion.rules.Item.required_arg
  step with item_arg_spec it text k ha as ⟨o, _⟩
  cases o <;> simp [core.option.Option.ok_or, WP.spec_ok]

set_option hygiene false in
/-- Step past a call that returns, and the `?` on its result. -/
local macro "tstep " t:term : tactic => `(tactic| (
  step with $t as ⟨_r, _⟩
  rcases _r with _v | _e <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] <;>
    first
    | (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok]; done)
    | skip))

/-- `auth_client_check` returns, and accepts only an `auth-client` with its three arguments. -/
theorem auth_client_check_spec (text : Str) (ha : asciiBounded (nats (sv text)))
    (it : onion.rules.Item) :
    onion.desc.auth_client_check text it ⦃ r => r = .Ok () → AuthOk text (itemOf it) ⦄ := by
  apply spec_of_total
  · unfold onion.desc.auth_client_check
    tstep required_arg_total it text 0#usize ha
    tstep b64_array_total 8#usize (by scalar_tac) _
    tstep required_arg_total it text 1#usize ha
    tstep b64_array_total 16#usize (by scalar_tac) _
    tstep required_arg_total it text 2#usize ha
    tstep b64_array_total 16#usize (by scalar_tac) _
  · rintro a h rfl
    exact auth_client_check_ok text ha it h

/-! ## The reader's loop -/

/-- The loop's state: the section holds the items read so far, which meet their rules, and the
model's items are those followed by the items from the lexer's position; while no `auth-client`
has been refused, each read so far has its three arguments. -/
def MiddleLoopInv (text : Str) (st : onion.rules.Section 4#usize × onion.rules.Items ×
    Option onion.rules.NetdocError) : Prop :=
  st.2.1.lexer.text = text ∧ Inv st.2.1.lexer ∧ st.2.1.failed = false ∧
    ∃ pre, SecRelM (nats (sv text)) st.1 pre ∧
      (∀ it ∈ pre, middleItemOk (nats (sv text)) it = true) ∧
      itemsFrom (nats (sv text)) 0 =
        (itemsFrom (nats (sv text)) st.2.1.lexer.position.val).map (pre ++ ·) ∧
      (st.2.2 = none → ∀ it ∈ pre, middleIndex (it.kw (nats (sv text))) = some 2 → AuthOk text it)

/-- What the loop returns when it accepts. -/
def MiddleLoopPost (text : Str) (y : (core.result.Result (Option onion.rules.NetdocError)
    onion.rules.NetdocError) × onion.rules.Section 4#usize) : Prop :=
  ∀ ac, y.1 = .Ok ac → ∃ its, itemsFrom (nats (sv text)) 0 = .ok its ∧
    (∀ it ∈ its, middleItemOk (nats (sv text)) it = true) ∧
    (∀ i < 4, 0 < middleCount (nats (sv text)) its i) ∧ SecRelM (nats (sv text)) y.2 its ∧
    (ac = none → ∀ it ∈ its, middleIndex (it.kw (nats (sv text))) = some 2 → AuthOk text it)

theorem opt_usize_eq (o : Option Std.Usize) (x : Std.Usize) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize o (some x) =
      ok (decide (o = some x)) := by
  cases o with
  | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some y =>
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqUsize,
      core.cmp.impls.PartialEqUsize.eq, Option.some.injEq]

theorem read_middle_body_spec (text : Str) (ha : asciiBounded (nats (sv text)))
    (sec : onion.rules.Section 4#usize) (items : onion.rules.Items)
    (ac : Option onion.rules.NetdocError) (hinv : MiddleLoopInv text (sec, items, ac)) :
    onion.desc.read_middle_loop.body text sec items ac ⦃ r =>
    match r with
    | .done y => MiddleLoopPost text y
    | .cont x' => MiddleLoopInv text x' ∧
        (nats (sv text)).length - x'.2.1.lexer.position.val <
          (nats (sv text)).length - items.lexer.position.val ⦄ := by
  obtain ⟨htext, hI, hf, pre, hs, hok, hits, hac⟩ := hinv
  dsimp only at htext hI hf hs hits hac
  unfold onion.desc.read_middle_loop.body
  step with next_item_spec items hI (by rw [htext]; exact ha) hf as ⟨o, items1, ht1, hI1, hpos1, hcase⟩
  rw [htext] at hcase
  have hTl := nats_sv_length text
  split at hcase
  · rename_i hlt
    split at hcase
    · obtain ⟨rfl, _⟩ := hcase
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok, MiddleLoopPost]
      simp
    · rename_i it q hit
      obtain ⟨it', rfl, hit', hq, hf1⟩ := hcase
      subst hit'
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hbnd : natBnd (nats (sv text)) items.lexer.position.val = true := by
        rw [← isCharBoundary_eq, ← htext]; exact hI.2.1
      obtain ⟨kw, hkw, hkwv⟩ := item_keyword_spec text ha _ hbnd it' q hit
      simp only [hkw, bind_ok]
      step as ⟨o1, ho1, ho14⟩
      step with middle_section_add_spec text ha sec pre hs it' kw hkw hkwv o1 ho1 ho14 as
        ⟨r1, sec1, hadd⟩
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok, MiddleLoopPost]
        simp
      | Ok u =>
        obtain ⟨hok1, hs1⟩ := hadd rfl
        have hits1 : itemsFrom (nats (sv text)) 0 =
            (itemsFrom (nats (sv text)) items1.lexer.position.val).map ((pre ++ [itemOf it']) ++ ·) := by
          rw [hits, hq, itemsFrom_step _ _ (by omega) _ _ hit]
          cases itemsFrom (nats (sv text)) q <;> simp [Except.map]
        have hok' : ∀ x ∈ pre ++ [itemOf it'], middleItemOk (nats (sv text)) x = true := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hok x hx
          · simp at hx; subst hx; exact hok1
        have hlt' : (nats (sv text)).length - items1.lexer.position.val <
            (nats (sv text)).length - items.lexer.position.val := by
          have hgt := itemAt_gt _ _ _ _ hit
          omega
        have hidx : o1 = some onion.desc.AUTH_CLIENT ↔
            middleIndex ((itemOf it').kw (nats (sv text))) = some 2 := by
          rw [← hkwv, ← ho1]
          constructor
          · rintro rfl; simp [onion.desc.AUTH_CLIENT]
          · intro e
            cases o1 with
            | none => simp at e
            | some x =>
              simp only [Option.map_some, Option.some.injEq] at e
              simp only [Option.some.injEq]
              apply UScalar.eq_of_val_eq
              simp [onion.desc.AUTH_CLIENT, e]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, opt_usize_eq]
        by_cases hb : o1 = some onion.desc.AUTH_CLIENT
        · rw [if_pos (by simp [hb])]
          cases ac with
          | some e =>
            simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
              if_false, WP.spec_ok]
            refine ⟨⟨by rw [ht1, htext], hI1, hf1, pre ++ [itemOf it'], hs1, hok', hits1,
              fun h => by cases h⟩, hlt'⟩
          | none =>
            simp only [core.option.Option.is_none, Option.isNone_none, if_true]
            step with auth_client_check_spec text ha it' as ⟨rc, hrc⟩
            cases rc with
            | Ok u' =>
              simp only [core.result.Result.err, bind_ok, WP.spec_ok]
              refine ⟨⟨by rw [ht1, htext], hI1, hf1, pre ++ [itemOf it'], hs1, hok', hits1, ?_⟩,
                hlt'⟩
              intro hn x hx hx2
              rcases List.mem_append.mp hx with hx | hx
              · exact hac rfl x hx hx2
              · simp at hx; subst hx; exact hrc rfl
            | Err e =>
              simp only [core.result.Result.err, bind_ok, WP.spec_ok]
              exact ⟨⟨by rw [ht1, htext], hI1, hf1, pre ++ [itemOf it'], hs1, hok', hits1,
                fun h => by cases h⟩, hlt'⟩
        · rw [if_neg (by simp [hb]), WP.spec_ok]
          refine ⟨⟨by rw [ht1, htext], hI1, hf1, pre ++ [itemOf it'], hs1, hok', hits1, ?_⟩, hlt'⟩
          intro hn x hx hx2
          rcases List.mem_append.mp hx with hx | hx
          · exact hac hn x hx hx2
          · simp at hx; subst hx; exact absurd (hidx.mpr hx2) hb
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := hcase
    simp only []
    step with middle_section_finish_spec (nats (sv text)) sec pre hs as ⟨rf, hrf⟩
    cases rf with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok, MiddleLoopPost]
      simp
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      intro ac' h'
      simp only [core.result.Result.Ok.injEq] at h'
      subst h'
      refine ⟨pre, ?_, hok, hrf rfl, hs, hac⟩
      rw [hits, itemsFrom_end _ _ (by omega)]
      simp [Except.map]

theorem read_middle_loop_spec (text : Str) (ha : asciiBounded (nats (sv text)))
    (sec : onion.rules.Section 4#usize) (items : onion.rules.Items)
    (ac : Option onion.rules.NetdocError) (hinv : MiddleLoopInv text (sec, items, ac)) :
    onion.desc.read_middle_loop text sec items ac ⦃ y => MiddleLoopPost text y ⦄ := by
  unfold onion.desc.read_middle_loop
  apply loop.spec_decr_nat
    (fun (st : onion.rules.Section 4#usize × onion.rules.Items × Option onion.rules.NetdocError) =>
      (nats (sv text)).length - st.2.1.lexer.position.val) (MiddleLoopInv text)
  · rintro ⟨sec', items', ac'⟩ hi
    simp only [Aeneas.Std.uncurry_apply_pair]
    apply WP.spec_mono (read_middle_body_spec text ha sec' items' ac' hi)
    intro r hr
    cases r <;> exact hr
  · exact hinv

/-- `read_middle` from an empty section: an accepted plaintext's items are the model's, meet
section 2.5.1.2's rules and fill the section; with no refusal returned, every `auth-client` has
its three arguments. -/
theorem read_middle_spec (text : Str) (ha : asciiBounded (nats (sv text)))
    (sec : onion.rules.Section 4#usize) (hs : SecRelM (nats (sv text)) sec []) :
    onion.desc.read_middle text sec ⦃ y => ∀ ac, y.1 = .Ok ac → ∃ its,
      items (nats (sv text)) = .ok its ∧ middleItemsOk (nats (sv text)) its ∧
      SecRelM (nats (sv text)) y.2 its ∧
      (ac = none → ∀ it ∈ its, middleIndex (it.kw (nats (sv text))) = some 2 → AuthOk text it) ⦄ := by
  unfold onion.desc.read_middle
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
    have hinv : MiddleLoopInv text (sec, it, none) := by
      refine ⟨ht, hI, hf, [], hs, by simp, ?_, fun _ x hx => by simp at hx⟩
      dsimp only
      rw [hp]
      cases itemsFrom (nats (sv text)) 0 <;> rfl
    apply WP.spec_mono (read_middle_loop_spec text ha sec it none hinv)
    intro y hy ac' he
    obtain ⟨its, h0, hok, hc, hs', hac⟩ := hy ac' he
    refine ⟨its, ?_, ⟨hok, fun i hi => ?_⟩, hs', hac⟩
    · unfold items; rw [hrf]; exact h0
    · have h1 := hc i hi
      by_cases h2 : i = 2
      · subst h2; simp only [beq_self_eq_true, if_true]; omega
      · have h3 := ((hs'.2 i hi).1 h2)
        simp only [beq_iff_eq, h2, if_false]
        omega

/-! ## `Middle::parse` -/

theorem auth_type_val : nats (sv onion.desc.AUTH_TYPE) = ascii "x25519" := by
  unfold onion.desc.AUTH_TYPE sv toStr; rw [Slice.from_val]; decide +kernel

/-- The item a section slot holds is the plaintext's first item with that keyword. -/
theorem middle_firsts_item (T : List Nat) (sec : onion.rules.Section 4#usize) (its : List Item)
    (hs : SecRelM T sec its) (k : Nat) (hk : k < 4) (it : onion.rules.Item)
    (h : sec.firsts.val[k]? = some (some it)) : middleItem T its k = some (itemOf it) := by
  have := (hs.2 k hk).2.2
  rw [h] at this
  simpa using this.symm

/-- What `Middle::parse` accepts (rend-spec-v3 section 2.5.1.2): the model's items, which meet
the section's rules (`desc-auth-type`, `desc-auth-ephemeral-key` and `encrypted` exactly once,
`auth-client` at least once); the first `desc-auth-type` is `x25519`; the ephemeral key is the
base64 of the first `desc-auth-ephemeral-key`'s argument; every `auth-client` has its client id,
IV and cookie in base64; and the `encrypted` bytes are the base64 body of the first `encrypted`
item's `MESSAGE` object. -/
def MiddleOk (text : Str) (m : onion.desc.Middle) : Prop :=
  ∃ its, items (nats (sv text)) = .ok its ∧ middleItemsOk (nats (sv text)) its ∧
    (∀ it ∈ its, middleIndex (it.kw (nats (sv text))) = some 2 → AuthOk text it) ∧
    (∃ it, middleItem (nats (sv text)) its 0 = some it ∧
      it.arg (nats (sv text)) 0 = some (ascii "x25519")) ∧
    (∃ it w, middleItem (nats (sv text)) its 1 = some it ∧
      it.arg (nats (sv text)) 0 = some (nats (sv w)) ∧
      _root_.ct_base64.EncodesEither m.ephemeral_key.val w.val) ∧
    (∃ it obj d t, middleItem (nats (sv text)) its 3 = some (itemOf it) ∧ it.object = some obj ∧
      onion.rules.Span.of obj.data text = ok d ∧
      _root_.ct_base64.Encodes .Standard m.encrypted.val (withoutNewlines d).val ∧
      onion.rules.Span.of obj.tag text = ok t ∧ nats (sv t) = nats (sv onion.desc.MESSAGE_TAG))

/-- `Middle::parse` accepts only a `MiddleOk` plaintext. -/
theorem middle_parse_ok (text : Str) (ha : asciiBounded (nats (sv text))) (m : onion.desc.Middle)
    (h : onion.desc.Middle.parse text = ok (.Ok m)) : MiddleOk text m := by
  unfold onion.desc.Middle.parse at h
  rw [middle_rules_eq, bind_ok] at h
  obtain ⟨sec0, hsec0, h⟩ := bind_ok_inv h
  have hs0 := of_spec (middle_section_new_rel (nats (sv text))) hsec0
  obtain ⟨⟨r, sec1⟩, hro, h⟩ := bind_ok_inv h
  have hread := of_spec (read_middle_spec text ha sec0 hs0) hro
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
  rcases r with ac | e
  rotate_left
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  simp only at h
  obtain ⟨its, hits, hok, hs1, hauth⟩ := hread ac rfl
  mcont it0 h0
  mcont w0 hw0
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases b
  rotate_left
  · simp at h
  simp only [Bool.false_eq_true, if_false] at h
  mcont it1 h1
  mcont w1 hw1
  mcont key hkey
  cases ac with
  | some e => simp at h
  | none =>
  simp only at h
  mcont it3 h3
  mcont enc henc
  simp only [ok.injEq, core.result.Result.Ok.injEq] at h
  subst h
  have f0 := required_ok _ _ _ h0
  have f1 := required_ok _ _ _ h1
  have f3 := required_ok _ _ _ h3
  simp only [onion.desc.DESC_AUTH_TYPE, onion.desc.DESC_AUTH_EPHEMERAL_KEY,
    onion.desc.ENCRYPTED] at f0 f1 f3
  refine ⟨its, hits, hok, hauth rfl,
    ⟨_, middle_firsts_item _ _ _ hs1 0 (by omega) it0 f0, ?_⟩,
    ⟨_, w1, middle_firsts_item _ _ _ hs1 1 (by omega) it1 f1, required_arg_ok' it1 text w1 ha _ hw1,
      b64_array_ok _ _ _ hkey⟩, ?_⟩
  · have e0 : (itemOf it0).arg (nats (sv text)) 0 = some (nats (sv w0)) :=
      required_arg_ok' it0 text w0 ha _ hw0
    rw [e0, str_ne_false _ _ hb, auth_type_val]
  · obtain ⟨obj, d, t, h1', h2', h3', h4', h5'⟩ := object_bytes_ok it3 text _ enc henc
    exact ⟨it3, obj, d, t, middle_firsts_item _ _ _ hs1 3 (by omega) it3 f3, h1', h2', h3', h4', h5'⟩

end AnonRpcTor.Proofs.OnionNetdoc
