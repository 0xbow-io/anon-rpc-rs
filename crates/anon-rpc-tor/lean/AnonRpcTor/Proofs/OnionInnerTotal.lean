/-
`Inner::parse` (`src/onion/inner.rs`) never panics: on every text within the `str` length bound,
it returns, accepting or refusing. The text is the second layer's plaintext of a hidden service's
descriptor, so the service controls it; a panic there would take down the client. In the model a
panic is Aeneas's `fail`: an integer overflow, an index out of range, or a `Vec` past `usize`.
-/
import AnonRpcTor.Proofs.OnionInnerParse
import AnonRpcTor.Proofs.OnionMiddle

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionInnerTotal

open AnonRpcTor.Spec
open AnonRpcTor.Spec.Netdoc (asciiBounded)
open AnonRpcTor.Proofs.Lexer (sv Inv)
open AnonRpcTor.Proofs.OnionNetdoc
open AnonRpcTor.Spec.OnionNetdoc (nextWord nthWord sepsEnd sepFrom slice)

set_option linter.unusedSimpArgs false

theorem tot_ok {α : Type} (a : α) : (ok a : Result α) ⦃ _ => True ⦄ := by simp [WP.spec_ok]

theorem tot_weaken {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) : x ⦃ _ => True ⦄ :=
  WP.spec_mono h (fun _ _ => trivial)

set_option hygiene false in
/-- Close a return, or a `?` that returns early. -/
local macro "fin" : tactic => `(tactic| first
  | (simp only [WP.spec_ok]; done)
  | (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.result.Result.Insts.CoreOpsTry.branch]; done))

/-! ## Leaves of `onion::rules` -/

theorem strRange_len (t : Str) (a b : Nat) : (sv (strRange t a b)).length ≤ (sv t).length := by
  rw [show sv (strRange t a b) = (strRange t a b).val from rfl, AnonRpcTor.Proofs.Lexer.strRange_val]
  simp [sv]

@[step] theorem span_of_tot (sp : onion.rules.Span) (text : Str) :
    onion.rules.Span.of sp text ⦃ s => (sv s).length ≤ (sv text).length ⦄ := by
  rw [span_of_eq, WP.spec_ok]
  split
  · exact strRange_len _ _ _
  · simp [sv_toStr_empty]

@[step] theorem keyword_tot (it : onion.rules.Item) (text : Str) :
    onion.rules.Item.impl.keyword it text ⦃ s => (sv s).length ≤ (sv text).length ⦄ :=
  span_of_tot _ _

theorem str_eq_tot (a b : Str) : Str.Insts.CoreCmpPartialEqStr.eq a b ⦃ _ => True ⦄ := by
  rw [str_eq_nats]; exact tot_ok _

@[step] theorem object_base64_tot (s : Str) : onion.rules.object_base64 s ⦃ _ => True ⦄ := by
  unfold onion.rules.object_base64
  step with _root_.ct_base64.decode_spec as ⟨r, _⟩
  cases r <;> fin

theorem object_bytes_tot (it : onion.rules.Item) (text tag : Str) :
    onion.rules.Item.object_bytes it text tag ⦃ _ => True ⦄ := by
  unfold onion.rules.Item.object_bytes
  cases ho : it.object with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]; fin
  | some ob =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with span_of_tot as ⟨s, _⟩
    step with object_base64_tot as ⟨r⟩
    rcases r with v | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with span_of_tot as ⟨s1, _⟩
      rw [str_eq_nats, bind_ok]
      split <;> fin
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; fin

theorem rule_check_tot (rule : onion.rules.Rule) (text : Str) (it : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) :
    onion.rules.Rule.check rule text it ⦃ _ => True ⦄ := by
  unfold onion.rules.Rule.check
  split
  · rename_i hpos
    have : (1 : Nat) ≤ rule.args_min.val := by scalar_tac
    step as ⟨i, hi⟩
    step with item_arg_spec it text i ha as ⟨o, _⟩
    cases o <;> cases rule.object <;> cases it.object <;> simp [WP.spec_ok]
  · cases rule.object <;> cases it.object <;> simp [WP.spec_ok]

theorem section_add_tot {N : Std.Usize} (sec : onion.rules.Section N) (text : Str)
    (idx : Option Std.Usize) (listed : Bool) (it : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) :
    onion.rules.Section.add sec text idx listed it ⦃ _ => True ⦄ := by
  unfold onion.rules.Section.add
  cases idx with
  | none =>
    simp only []
    step with keyword_tot as ⟨s, _⟩
    obtain ⟨bs, hb, _⟩ := as_bytes_ex s
    rw [hb, bind_ok]
    simp only [core.slice.Slice.first, core.option.OptionShared0T.copied, bind_ok, opt_eq]
    split
    · fin
    split
    · fin
    cases it.object with
    | none => fin
    | some ob =>
      step with span_of_tot as ⟨s2, _⟩
      step with object_base64_tot as ⟨r⟩
      rcases r with v | e <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] <;> fin
  | some i =>
    simp only [lift_to_slice, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.get, core.option.OptionShared0T.copied]
    split
    · fin
    split
    · fin
    rename_i rule _ seen _
    split
    · split
      · step with rule_check_tot _ text it ha as ⟨r⟩
        rcases r with v | e <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        · fin
        · fin
      · fin
    · step with rule_check_tot _ text it ha as ⟨r⟩
      rcases r with v | e <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      · simp only [lift, bind_ok, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
          Std.uncurry_apply_pair]
        rcases sec.seen.to_slice_mut with ⟨s2, b2⟩
        rcases sec.firsts.to_slice_mut with ⟨s3, b3⟩
        cases h2 : (↑s2 : List Bool)[(↑i : Nat)]? <;>
          cases h3 : (↑s3 : List (Option onion.rules.Item))[(↑i : Nat)]? <;>
          simp [h2, h3, WP.spec_ok]
      · fin

theorem section_get_tot {N : Std.Usize} (sec : onion.rules.Section N) (i : Std.Usize) :
    onion.rules.Section.get sec i ⦃ _ => True ⦄ := by
  unfold onion.rules.Section.get
  simp [lift_to_slice, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, core.option.OptionShared0T.copied,
    core.option.OptionOption.flatten, WP.spec_ok]

theorem section_required_tot {N : Std.Usize} (sec : onion.rules.Section N) (i : Std.Usize) :
    onion.rules.Section.required sec i ⦃ _ => True ⦄ := by
  unfold onion.rules.Section.required
  step with section_get_tot as ⟨o⟩
  cases o <;> simp [core.option.Option.ok_or, WP.spec_ok]

theorem section_finish_tot {N : Std.Usize} (sec : onion.rules.Section N) :
    onion.rules.Section.finish sec ⦃ _ => True ⦄ := by
  unfold onion.rules.Section.finish
  step with AnonRpcTor.Proofs.OnionNetdoc.all_present_true as ⟨b, _⟩
  split <;> fin

theorem nextWord_shrink (r : List Nat) (x : List Nat) (h : (nextWord r).1 = some x) :
    (nextWord r).2.length < r.length := by
  unfold nextWord at h ⊢
  simp only at h ⊢
  split at h
  · cases h
  · rename_i hne
    simp only [List.length_drop]
    unfold slice at hne
    have h1 : (r.drop (sepsEnd r 0 true)) ≠ [] := by
      intro e; apply hne; rw [e]; simp
    have h2 : sepFrom r (sepsEnd r 0 true) true - sepsEnd r 0 true ≠ 0 := by
      intro e; apply hne; rw [e]; simp
    have h3 : sepsEnd r 0 true < r.length := by
      by_contra hc; apply h1; simp; omega
    omega

theorem contains_tot (w : onion.rules.Words) (wanted : Str) (ht : w.tab_splits = true)
    (ha : asciiBounded (nats (sv w.rest))) :
    onion.rules.Words.contains w wanted ⦃ _ => True ⦄ := by
  unfold onion.rules.Words.contains onion.rules.Words.contains_loop
  apply loop.spec_decr_nat (fun (w : onion.rules.Words) => (sv w.rest).length)
    (fun w => w.tab_splits = true ∧ asciiBounded (nats (sv w.rest)))
  · rintro w' ⟨ht', ha'⟩
    unfold onion.rules.Words.contains_loop.body
    step with next_word_spec w' ht' ha' as ⟨o, w2, h1, h2, h3, h4⟩
    cases o with
    | none => fin
    | some word =>
      simp only []
      rw [str_eq_nats, bind_ok]
      split
      · fin
      · rw [WP.spec_ok]
        refine ⟨h3, AnonRpcTor.Proofs.Lexer.asciiBounded_infix h4 ha', ?_⟩
        · have hs := nextWord_shrink (nats (sv w'.rest)) (nats (sv word)) (by rw [← h1]; rfl)
          rw [← h2] at hs
          simpa [nats] using hs
  · exact ⟨ht, ha⟩

theorem has_arg_tot (it : onion.rules.Item) (text wanted : Str)
    (ha : asciiBounded (nats (sv text))) :
    onion.rules.Item.has_arg it text wanted ⦃ _ => True ⦄ := by
  unfold onion.rules.Item.has_arg onion.rules.Item.impl.args onion.rules.Words.new
  rw [span_of_eq, bind_ok, bind_ok]
  split
  · have ha' := AnonRpcTor.Proofs.Lexer.asciiBounded_infix
      (AnonRpcTor.Proofs.Lexer.strRange_infix text it.args.start.val it.args.end.val) ha
    step with contains_tot ⟨strRange text it.args.start.val it.args.end.val, true⟩ wanted rfl ha'
      as ⟨p⟩
  · have ha' : asciiBounded (nats (sv (toStr ""))) := by
      rw [sv_toStr_empty]; intro i hi; simp at hi
    step with contains_tot ⟨toStr "", true⟩ wanted rfl ha' as ⟨p⟩

theorem arg_is_tot (it : onion.rules.Item) (text : Str) (k : Std.Usize) (wanted : Str)
    (ha : asciiBounded (nats (sv text))) :
    onion.rules.Item.arg_is it text k wanted ⦃ _ => True ⦄ := by
  unfold onion.rules.Item.arg_is
  step with item_arg_spec it text k ha as ⟨o, _⟩
  cases o with
  | none => fin
  | some a => exact str_eq_tot _ _

/-! ## Leaves of `onion::inner` -/

theorem point_tot (key : Array Std.U8 32#usize) : onion.inner.point key ⦃ _ => True ⦄ := by
  unfold onion.inner.point
  step with ecc_25519.decompress_lenient_spec key as ⟨o, _, _⟩
  cases o <;> simp [core.option.Option.map, core.option.Option.ok_or,
    onion.inner.point.closure.Insts.CoreOpsFunctionFnOnceTupleEdwardsPointTuple,
    onion.inner.point.closure.Insts.CoreOpsFunctionFnOnceTupleEdwardsPointTuple.call_once, WP.spec_ok]

theorem certified_tot (bytes : Slice Std.U8) (t : cert.CertType) :
    onion.inner.certified bytes t ⦃ _ => True ⦄ := by
  unfold onion.inner.certified
  step with AnonRpcTor.Proofs.Cert.ed_parse_spec bytes as ⟨r, _⟩
  rcases r with ec | e
  · simp only []
    step with AnonRpcTor.Proofs.Cert.of_type_spec ec t as ⟨r1, _⟩
    rcases r1 with ec1 | e1
    · simp only []
      cases hs : ec1.signed_with with
      | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]; fin
      | some k =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        split
        · fin
        · step with point_tot as ⟨r3⟩
          rcases r3 with v | e3 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          · step with AnonRpcTor.Proofs.Cert.expires_s_spec as ⟨i, _⟩
          · fin
    · fin
  · fin

theorem signer_tot (self : onion.inner.Collected) (c : onion.inner.Certified) :
    onion.inner.Collected.signer self c ⦃ _ => True ⦄ := by
  unfold onion.inner.Collected.signer
  have hm : ∃ e, core.option.Option.map_or
      onion.inner.Collected.signer.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64
      self.expires_s c.expires_s c = ok e := by
    cases self.expires_s <;> simp [core.option.Option.map_or,
      onion.inner.Collected.signer.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]
  obtain ⟨e, he⟩ := hm
  rw [he, bind_ok]
  cases self.signing_key with
  | none =>
    simp only []
    step with point_tot as ⟨r⟩
    rcases r with v | e2 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] <;> fin
  | some key =>
    simp only []
    rw [AnonRpcTor.Proofs.OnionNetdoc.array_u8_eq, bind_ok]
    split <;> fin

theorem ntor_key_tot (n : onion.inner.Ntor) (text : Str) (ha : asciiBounded (nats (sv text))) :
    onion.inner.Ntor.key n text ⦃ _ => True ⦄ := by
  unfold onion.inner.Ntor.key
  split
  · fin
  cases n.first with
  | none => fin
  | some it =>
    simp only []
    step with required_arg_total it text 1#usize ha as ⟨r⟩
    rcases r with v | e <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    · exact b64_array_total 32#usize (by scalar_tac) v
    · fin

/-! ## Argument lengths -/

theorem slice_len (r : List Nat) (a b : Nat) : (slice r a b).length ≤ r.length := by
  unfold slice; simp

theorem nthWord_len : ∀ (k : Nat) (r w : List Nat), nthWord r k = some w → w.length ≤ r.length
  | 0, r, w, h => by
    unfold nthWord nextWord at h
    simp only at h
    split at h
    · cases h
    · cases h; exact slice_len _ _ _
  | k + 1, r, w, h => by
    unfold nthWord at h
    split at h
    · cases h
    · rename_i x r' hn
      have h1 := nthWord_len k r' w h
      have h2 : r'.length ≤ r.length := by
        have : r' = (nextWord r).2 := by rw [hn]
        rw [this]; unfold nextWord; simp
      omega

/-- A required argument is no longer than the text. -/
theorem required_arg_len (it : onion.rules.Item) (text s : Str) (k : Std.Usize)
    (ha : asciiBounded (nats (sv text)))
    (h : onion.rules.Item.required_arg it text k = ok (.Ok s)) :
    (sv s).length ≤ (sv text).length := by
  have h1 := required_arg_ok' it text s ha k h
  unfold AnonRpcTor.Spec.OnionNetdoc.Item.arg at h1
  have h2 := nthWord_len _ _ _ h1
  unfold AnonRpcTor.Spec.OnionNetdoc.Span.of at h2
  have h4 := slice_len (nats (sv text)) (itemOf it).args.start (itemOf it).args.stop
  simp only [nats, List.length_map] at h2 h4
  omega

theorem textLength_ge (a : _root_.ct_base64.Alphabet) (n : Nat) :
    n ≤ _root_.ct_base64.textLength a n := by
  unfold _root_.ct_base64.textLength _root_.ct_base64.symbolCount
  split <;> omega

theorem decodes_len (t : List Std.U8) (v : alloc.vec.Vec Std.U8)
    (h : _root_.ct_base64.DecodesEither t (.Ok v)) : v.val.length ≤ t.length := by
  rcases h with h | h <;> (rw [h.1]; exact textLength_ge _ _)

/-! ## Link specifiers -/

theorem link_specifiers_loop_tot (bytes : Slice Std.U8) (at0 : Std.Usize) (left : Std.U8)
    (hb : bytes.length + 257 ≤ Usize.max) (h0 : at0.val ≤ bytes.length + 256) :
    onion.inner.link_specifiers_ok_loop bytes at0 left ⦃ _ => True ⦄ := by
  unfold onion.inner.link_specifiers_ok_loop
  apply loop.spec_decr_nat (fun (p : Std.Usize × Std.U8) => p.2.val)
    (fun p => p.1.val ≤ bytes.length + 256)
  · rintro ⟨a, l⟩ ha
    simp only [] at ha ⊢
    unfold onion.inner.link_specifiers_ok_loop.body
    by_cases hl : l > 0#u8
    · simp only [hl, ite_true]
      by_cases hat : a < Slice.len bytes
      · simp only [hat, ite_true]
        have hat' : a.val < bytes.length := by scalar_tac
        step as ⟨i1, hi1⟩
        rw [byte_at_eq, bind_ok]
        simp only [lift, bind_ok]
        generalize (↑bytes : List Std.U8)[(↑i1 : Nat)]?.getD 0#u8 = b
        have hb8 := core.convert.num.FromUsizeU8.from_val_eq b
        generalize core.convert.num.FromUsizeU8.from b = u at hb8
        have hbv : b.val < 256 := b.hBounds
        step with Usize.add_spec as ⟨i4, hi4⟩
        step with Usize.add_spec as ⟨at1, hat1⟩
        step as ⟨left1, hleft1⟩
        scalar_tac
      · simp only [hat, ite_false]; fin
    · simp only [hl, ite_false]; fin
  · exact h0

theorem link_specifiers_ok_tot (bytes : Slice Std.U8) (hb : bytes.length + 257 ≤ Usize.max) :
    onion.inner.link_specifiers_ok bytes ⦃ _ => True ⦄ := by
  unfold onion.inner.link_specifiers_ok
  simp only [core.slice.Slice.first, bind_ok]
  cases hv : bytes.val with
  | nil => fin
  | cons c _ =>
    simp only [List.head?_cons]
    have hl1 : (1#usize).val ≤ bytes.length + 256 := by simp
    step with link_specifiers_loop_tot bytes 1#usize c hb hl1 as ⟨a, l⟩
    split <;> fin

/-! ## Protocol versions -/

@[step] theorem strict_number_tot (text : Str) : onion.inner.strict_number text ⦃ _ => True ⦄ := by
  unfold onion.inner.strict_number
  obtain ⟨b, hb, _⟩ := as_bytes_ex text
  rw [hb, bind_ok]
  simp only [core.slice.Slice.first, core.option.OptionShared0T.copied, bind_ok]
  have hp := tot_weaken (parse_unsigned_spec text)
  split <;> (try split) <;> simp_all [WP.spec_ok]

@[step] theorem byte_from_tot (bytes : Slice Std.U8) (fr : Std.Usize) (w : Std.U8)
    (h : fr.val ≤ bytes.length) :
    onion.inner.byte_from bytes fr w ⦃ r => fr.val ≤ r.val ∧ r.val ≤ bytes.length ⦄ := by
  unfold onion.inner.byte_from onion.inner.byte_from_loop
  apply loop.spec_decr_nat (fun (s : Std.Usize) => bytes.length - s.val)
    (fun s => fr.val ≤ s.val ∧ s.val ≤ bytes.length)
  · rintro a ⟨h1, h2⟩
    unfold onion.inner.byte_from_loop.body
    by_cases hl : a < Slice.len bytes
    · simp only [hl, ite_true]
      rw [byte_at_eq, bind_ok]
      split
      · step with Usize.add_spec as ⟨a1, ha1⟩
        skip
        scalar_tac
      · simp only [WP.spec_ok]; exact ⟨h1, h2⟩
    · simp only [hl, ite_false, WP.spec_ok]; exact ⟨h1, h2⟩
  · exact ⟨le_refl _, h⟩

@[step] theorem range_mask_tot (range : Str) (sup : Std.U64) :
    onion.inner.range_mask range sup ⦃ _ => True ⦄ := by
  unfold onion.inner.range_mask
  obtain ⟨b, hb, hbv⟩ := as_bytes_ex range
  rw [hb, bind_ok]
  step with byte_from_tot b 0#usize 45#u8 (by simp) as ⟨dash, _, hd⟩
  simp only [core.str.Str.len, bind_ok]
  split
  · rename_i hlt
    simp only [core.str.Str.get, core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr,
      core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
    split
    · simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
      step with Usize.add_spec as ⟨i1, _⟩
      simp only [core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr,
        core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
      split
      · simp only [bind_ok]
        apply WP.spec_bind (strict_number_tot _)
        intro o2 _
        cases o2 with
        | none => fin
        | some v2 =>
          simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
          apply WP.spec_bind (strict_number_tot _)
          intro o3 _
          cases o3 with
          | none => fin
          | some v3 =>
            simp only [bind_ok, onion.inner.PROTO_VERSION_MAX,
              core.option.Option.Insts.CoreOpsTry_traitTry.branch]
            split
            · fin
            split
            · fin
            split
            · fin
            rename_i h2 h3 h23
            step as ⟨i2, hi2⟩
            step as ⟨i3, _⟩
            step as ⟨i4, _⟩
            simp only [lift, bind_ok]
            split <;> fin
      · fin
    · fin
  · apply WP.spec_bind (strict_number_tot _)
    intro o _
    cases o with
    | none => fin
    | some v =>
      simp only [bind_ok, onion.inner.PROTO_VERSION_MAX,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch]
      repeat (split; (· fin))
      step as ⟨i1, _⟩
      step as ⟨i2, _⟩
      step as ⟨i3, _⟩
      simp only [lift, bind_ok]
      split <;> fin

theorem version_mask_tot (versions : Str) : onion.inner.version_mask versions ⦃ _ => True ⦄ := by
  unfold onion.inner.version_mask
  simp only [core.str.Str.is_empty, bind_ok]
  split
  · fin
  obtain ⟨b, hb, hbv⟩ := as_bytes_ex versions
  rw [hb, bind_ok]
  unfold onion.inner.version_mask_loop
  apply loop.spec_decr_nat (fun (p : Std.U64 × Std.Usize) => b.length - p.2.val)
    (fun p => p.2.val ≤ b.length)
  · rintro ⟨sup, st⟩ hst
    simp only [] at hst ⊢
    unfold onion.inner.version_mask_loop.body
    step with byte_from_tot b st 44#u8 hst as ⟨e, he1, he2⟩
    simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr,
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
    split
    · simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
      apply WP.spec_bind (range_mask_tot _ _)
      intro o _
      cases o with
      | none => fin
      | some m =>
        simp only [bind_ok]
        split
        · fin
        · rename_i hlt
          step with Usize.add_spec as ⟨s1, hs1⟩
          scalar_tac
    · fin
  · simp

theorem protocol_name_ok_tot (nm : Slice Std.U8) :
    onion.inner.protocol_name_ok nm ⦃ _ => True ⦄ := by
  unfold onion.inner.protocol_name_ok
  apply WP.spec_bind (Pₘ := fun _ => True)
  · unfold onion.inner.protocol_name_ok_loop
    apply loop.spec_decr_nat (fun (s : Std.Usize) => nm.length - s.val)
      (fun s => s.val ≤ nm.length)
    · intro a ha
      unfold onion.inner.protocol_name_ok_loop.body
      by_cases hl : a < Slice.len nm
      · simp only [hl, ite_true]
        rw [byte_at_eq, bind_ok, alnum_eq, bind_ok]
        split
        · step with Usize.add_spec as ⟨a1, _⟩
          scalar_tac
        · split
          · step with Usize.add_spec as ⟨a1, _⟩
            scalar_tac
          · fin
      · simp only [hl, ite_false]; fin
    · simp
  · intro _ _
    simp only [core.slice.Slice.is_empty, bind_ok]
    split
    · fin
    · split <;> fin

theorem ite_wp {α : Type} {c : Prop} [Decidable c] {x y : Result α} {P : α → Prop}
    (h1 : x ⦃ P ⦄) (h2 : y ⦃ P ⦄) : (if c then x else y) ⦃ P ⦄ := by
  split
  · exact h1
  · exact h2

theorem known_protocol_spec (nm : Str) :
    onion.inner.known_protocol nm ⦃ o => ∀ i, o = some i → i.val ≤ 12 ⦄ := by
  unfold onion.inner.known_protocol
  simp only [str_eq_nats, bind_ok]
  repeat' (first
    | (apply ite_wp)
    | (rw [WP.spec_ok]; rintro i ⟨⟩; simp)
    | (rw [WP.spec_ok]; rintro i ⟨⟩))

theorem protocol_entry_spec (entry : Str) (seen : Std.U16)
    (hl : (sv entry).length < Usize.max) :
    onion.inner.protocol_entry entry seen ⦃ o =>
      ∀ s l, o = some (s, some l) → l.val ≤ (sv entry).length ⦄ := by
  unfold onion.inner.protocol_entry
  obtain ⟨b, hb, hbv⟩ := as_bytes_ex entry
  rw [hb, bind_ok]
  have hbl : b.length = (sv entry).length := by simp [Slice.length, hbv]
  step with byte_from_tot b 0#usize 61#u8 (by simp) as ⟨eq, _, heq⟩
  simp only [core.str.Str.get, core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
  split
  · simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    step with Usize.add_spec as ⟨i, _⟩
    simp only [core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr,
      core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
    split
    · simp only [bind_ok]
      apply WP.spec_bind (version_mask_tot _)
      intro o2 _
      cases o2 with
      | none => fin
      | some v2 =>
        simp only [bind_ok]
        apply WP.spec_bind (known_protocol_spec _)
        intro o3 h3
        cases o3 with
        | none =>
          simp only []
          obtain ⟨b1, hb1, hb1v⟩ := as_bytes_ex (Slice.from (List.take eq.val entry.val) (by
            simp only [List.length_take]; scalar_tac))
          rw [hb1, bind_ok]
          apply WP.spec_bind (protocol_name_ok_tot _)
          intro c _
          split
          · split
            · simp only [core.str.Str.len, bind_ok, WP.spec_ok]
              intro s l h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              simp only [Slice.len, sv, Slice.length] at *
              rw [show ∀ n h, (Usize.ofNatCore n h).val = n from fun n h => UScalar.ofNatCore_val_eq h]
              simp
            · simp [WP.spec_ok]
          · simp [WP.spec_ok]
        | some k =>
          simp only []
          have hk := h3 k rfl
          step as ⟨bit, _⟩
          simp only [lift, bind_ok]
          split <;> simp [WP.spec_ok]
    · fin
  · fin

theorem word_span_tot (bytes : Slice Std.U8) (fr : Std.Usize) (h : fr.val ≤ bytes.val.length) :
    onion.rules.word_span bytes fr false ⦃ e =>
      fr.val ≤ e.start.val ∧ e.start.val ≤ e.«end».val ∧ e.«end».val ≤ bytes.val.length ⦄ := by
  unfold onion.rules.word_span
  step with separators_end_spec bytes fr false h as ⟨st, hst1, hst2⟩
  step with separator_from_spec bytes st false hst2 as ⟨en, hen1, hen2⟩
  have hl : (nats bytes.val).length = bytes.val.length := by simp [nats]
  have h1 := sepsEnd_cases (nats bytes.val) fr.val false (by omega)
  have h2 := sepFrom_le (nats bytes.val) st.val false (by omega)
  refine ⟨?_, ?_, hen2⟩
  · rcases h1 with h1 | h1 <;> omega
  · omega

theorem protocols_check_tot (text : Str) (hmax : 2 * (sv text).length ≤ Usize.max) :
    onion.inner.protocols_check text ⦃ _ => True ⦄ := by
  unfold onion.inner.protocols_check
  obtain ⟨b, hb, hbv⟩ := as_bytes_ex text
  rw [hb, bind_ok]
  have hbl : b.val.length = (sv text).length := by simp [hbv]
  unfold onion.inner.protocols_check_loop
  apply loop.spec_decr_nat
    (fun (p : Std.Usize × Std.U16 × alloc.vec.Vec onion.rules.Span) => b.val.length - p.1.val)
    (fun p => p.1.val ≤ b.val.length ∧ p.2.2.val.length ≤ p.1.val)
  · rintro ⟨at1, seen, unk⟩ ⟨h1, h2⟩
    simp only [] at h1 h2 ⊢
    unfold onion.inner.protocols_check_loop.body
    step with word_span_tot b at1 h1 as ⟨e, he1, he2, he3⟩
    by_cases hse : e.start = e.«end»
    · simp only [hse, ite_true]
      simp [onion.inner.names_distinct, WP.spec_ok]
      split <;> simp
    · simp only [hse, ite_false]
      have hlt : e.start.val < e.«end».val := by
        have : e.start.val ≠ e.«end».val := fun h => hse (by scalar_tac)
        omega
      step with span_of_tot e text as ⟨s, hs⟩
      have hpos : 0 < Usize.max := by scalar_tac
      apply WP.spec_bind (protocol_entry_spec s seen (by omega))
      intro o ho
      cases o with
      | none => fin
      | some v =>
        obtain ⟨seen1, ul⟩ := v
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
        cases ul with
        | none =>
          show (ok (ControlFlow.cont (e.«end», seen1, unk)) :
            Result (ControlFlow _ (Option Unit))) ⦃ _ ⦄
          simp only [WP.spec_ok]
          and_intros <;> omega
        | some l =>
          have hl := ho seen1 l rfl
          try simp only []
          step with Usize.add_spec as ⟨i, hi⟩
          step with alloc.vec.Vec.push_spec as ⟨u1, hu1⟩
          simp only [WP.spec_ok, hu1, List.length_append, List.length_singleton]
          and_intros <;> omega
  · simp

theorem flow_control_tot (text : Str) (item : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) :
    onion.inner.flow_control text item ⦃ _ => True ⦄ := by
  unfold onion.inner.flow_control
  apply WP.spec_bind (required_arg_total item text 1#usize ha)
  intro r _
  cases r with
  | Err e => fin
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (tot_weaken (parse_unsigned_spec v))
    intro o _
    simp only [core.option.Option.and_then, core.option.Option.filter,
      onion.inner.flow_control.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU8,
      onion.inner.flow_control.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU8.call_once,
      onion.inner.flow_control.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool,
      onion.inner.flow_control.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once,
      U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from]
    cases o with
    | none => fin
    | some n =>
      simp only [core.num.tryFromUScalar]
      by_cases hn : n.val ≤ UScalar.max .U8
      · simp only [hn, ite_true, decide_true, bind_ok, core.result.Result.ok]
        by_cases hz : (UScalar.cast UScalarTy.U8 n != 0#u8) = true
        · simp only [hz, ite_true, bind_ok, core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch]
          apply WP.spec_bind (required_arg_total item text 0#usize ha)
          intro r2 _
          cases r2 with
          | Err e => fin
          | Ok v2 =>
            simp only [bind_ok]
            apply WP.spec_bind (version_mask_tot v2)
            intro o3 _
            cases o3 <;> fin
        · simp only [hz, Bool.false_eq_true, ite_false, bind_ok, core.option.Option.ok_or]
          fin
      · simp only [hn, ite_false, decide_false, bind_ok, core.result.Result.ok]
        fin

theorem link_specifiers_tot (text : Str) (item : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) (hb : (sv text).length + 257 ≤ Usize.max) :
    onion.inner.link_specifiers text item ⦃ _ => True ⦄ := by
  unfold onion.inner.link_specifiers
  apply WP.spec_bind (Pₘ := fun r => ∀ v, r = .Ok v → (sv v).length ≤ (sv text).length)
  · exact spec_of_total (required_arg_total item text 0#usize ha)
      (fun r hr v hv => required_arg_len item text v 0#usize ha (hv ▸ hr))
  intro r hr
  cases r with
  | Err e => fin
  | Ok v =>
    have hv := hr v rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨b, hb1, hbv⟩ := as_bytes_ex v
    rw [hb1, bind_ok]
    apply WP.spec_bind (_root_.ct_base64.decode_padding_optional_spec b)
    intro d hd
    cases d with
    | Err e =>
      simp only [core.result.Result.map_err, bind_ok,
        onion.inner.link_specifiers.closure.Insts.CoreOpsFunctionFnOnceTupleErrorNetdocError,
        onion.inner.link_specifiers.closure.Insts.CoreOpsFunctionFnOnceTupleErrorNetdocError.call_once]
      fin
    | Ok w =>
      have hw := decodes_len _ _ hd
      simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      apply WP.spec_bind (link_specifiers_ok_tot _ (by
        simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val] at *
        rw [hbv] at hw
        omega))
      intro c _
      split <;> fin

theorem header_index_tot (k : Str) : onion.inner.header_index k ⦃ _ => True ⦄ := by
  unfold onion.inner.header_index
  simp only [str_eq_nats, bind_ok]
  repeat' (first | (apply ite_wp) | exact tot_ok _)

theorem listed_tot (k : Str) : onion.inner.listed k ⦃ _ => True ⦄ := by
  unfold onion.inner.listed
  simp only [str_eq_nats, bind_ok]
  repeat' (first | (apply ite_wp) | exact tot_ok _)

theorem intro_index_tot (k : Str) : onion.inner.intro_index k ⦃ _ => True ⦄ := by
  unfold onion.inner.intro_index
  simp only [str_eq_nats, bind_ok]
  repeat' (first | (apply ite_wp) | exact tot_ok _)

theorem opt_usize_eq_tot (a b : Option Std.Usize) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize a b
      ⦃ _ => True ⦄ := by
  cases a <;> cases b <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, WP.spec_ok, core.cmp.PartialEqUsize]

theorem ntor_see_tot (n : onion.inner.Ntor) (text : Str) (item : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) :
    onion.inner.Ntor.see n text item ⦃ _ => True ⦄ := by
  unfold onion.inner.Ntor.see
  apply WP.spec_bind (arg_is_tot item text 0#usize _ ha)
  intro b _
  by_cases hb : b = true <;> simp [hb, WP.spec_ok] <;> apply ite_wp <;> exact tot_ok _

theorem intro_add_tot (self : onion.inner.Intro) (text : Str) (item : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) :
    onion.inner.Intro.add self text item ⦃ _ => True ⦄ := by
  unfold onion.inner.Intro.add
  apply WP.spec_bind (keyword_tot item text); intro k _
  apply WP.spec_bind (intro_index_tot k); intro idx _
  apply WP.spec_bind (listed_tot k); intro b _
  apply WP.spec_bind (section_add_tot _ text idx b item ha)
  rintro ⟨r, sec⟩ _
  simp only [Std.uncurry_apply_pair]
  cases r with
  | Err e => fin
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (opt_usize_eq_tot _ _); intro b1 _
    apply WP.spec_bind (Pₘ := fun _ => True)
    · split
      · exact ntor_see_tot _ _ _ ha
      · exact tot_ok _
    intro n _
    apply WP.spec_bind (opt_usize_eq_tot _ _); intro b2 _
    split
    · apply WP.spec_bind (ntor_see_tot _ _ _ ha); intro _ _; fin
    · fin

theorem header_item_spec (self : onion.inner.Parser) (text : Str) (item : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) :
    onion.inner.Parser.header_item self text item ⦃ r =>
      r.2.collected = self.collected ∧ r.2.intro = self.intro ⦄ := by
  unfold onion.inner.Parser.header_item
  apply WP.spec_bind (keyword_tot item text); intro k _
  apply WP.spec_bind (header_index_tot k); intro idx _
  apply WP.spec_bind (listed_tot k); intro b _
  apply WP.spec_bind (section_add_tot _ text idx b item ha)
  rintro ⟨r, sec⟩ _
  simp only [Std.uncurry_apply_pair]
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, WP.spec_ok]
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (opt_usize_eq_tot _ _); intro b1 _
    split
    · split
      · apply WP.spec_bind (required_arg_total item text 0#usize ha); intro r1 _
        cases r1 with
        | Ok arg =>
          simp only [str_eq_nats, bind_ok]
          split
          · split <;> simp [WP.spec_ok]
          · simp [WP.spec_ok]
        | Err e => simp [WP.spec_ok]
      · simp [WP.spec_ok]
    · simp [WP.spec_ok]

set_option hygiene false in
/-- The header's last two items: `flow-control`, then `single-onion-service`. -/
local macro "flowtac" : tactic => `(tactic| (
  try dsimp only
  apply WP.spec_bind (section_get_tot _ _); intro o3 _; cases o3
  · try dsimp only
    apply WP.spec_bind (section_get_tot _ _); intro _ _; simp [WP.spec_ok]
  · try dsimp only
    apply WP.spec_bind (flow_control_tot _ _ ha); intro r3 _; cases r3
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (section_get_tot _ _); intro _ _; simp [WP.spec_ok]
    · fin))

set_option hygiene false in
/-- The header after `create2-formats` and `intro-auth-required`: `protocols`, then `flowtac`. -/
local macro "tailtac" : tactic => `(tactic| (
  try dsimp only
  apply WP.spec_bind (section_get_tot _ _); intro o1 _; cases o1
  · flowtac
  · try dsimp only
    apply WP.spec_bind (span_of_tot _ _); intro s hs
    apply WP.spec_bind (protocols_check_tot s (by omega)); intro o2 _; cases o2
    · fin
    · simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      flowtac))

theorem header_check_tot (text : Str) (header : onion.rules.Section 6#usize)
    (pow : Option onion.rules.NetdocError) (ha : asciiBounded (nats (sv text)))
    (hm : 2 * (sv text).length ≤ Usize.max) :
    onion.inner.Header.check text header pow ⦃ _ => True ⦄ := by
  unfold onion.inner.Header.check
  apply WP.spec_bind (section_required_tot _ _); intro r _; cases r
  case Err => fin
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (has_arg_tot _ _ _ ha); intro b _
  split
  · apply WP.spec_bind (section_get_tot _ _); intro o _; cases o
    · try dsimp only
      cases pow
      · tailtac
      · fin
    · try dsimp only
      apply WP.spec_bind (has_arg_tot _ _ _ ha); intro b1 _
      split
      · cases pow
        · tailtac
        · fin
      · fin
  · fin

/-! ## The collected introduction points -/

set_option hygiene false in
/-- Close a `?` that returns early with the state `st`, given `st`'s facts. -/
local macro "early" : tactic => `(tactic|
  simp_all [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok,
      core.result.Result.Insts.CoreOpsTry.branch])

theorem signer_spec (self : onion.inner.Collected) (c : onion.inner.Certified) :
    onion.inner.Collected.signer self c ⦃ r =>
      r.2.certs = self.certs ∧ r.2.intro_points = self.intro_points ⦄ := by
  unfold onion.inner.Collected.signer
  have hm : ∃ e, core.option.Option.map_or
      onion.inner.Collected.signer.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64
      self.expires_s c.expires_s c = ok e := by
    cases self.expires_s <;> simp [core.option.Option.map_or,
      onion.inner.Collected.signer.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]
  obtain ⟨e, he⟩ := hm
  rw [he, bind_ok]
  cases self.signing_key with
  | none =>
    simp only []
    apply WP.spec_bind (point_tot _)
    intro r _
    rcases r with v | e2 <;> early
  | some key =>
    simp only []
    rw [AnonRpcTor.Proofs.OnionNetdoc.array_u8_eq, bind_ok]
    split <;> simp [WP.spec_ok]

theorem opt_ne_ex (o : Option (Array Std.U8 32#usize)) (y : Array Std.U8 32#usize) :
    ∃ b, core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      (Array.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8)) o (some y) = ok b := by
  cases o with
  | none =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some x =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, Array.Insts.CoreCmpPartialEqArray,
      AnonRpcTor.Proofs.OnionNetdoc.array_u8_eq]
    try exact Classical.em _

/-- `intro_point` adds at most the two certificates of the point it closes. -/
theorem intro_point_spec (self : onion.inner.Collected) (text : Str) (intro : onion.inner.Intro)
    (ha : asciiBounded (nats (sv text))) (hb : (sv text).length + 257 ≤ Usize.max)
    (hc : self.certs.val.length + 2 ≤ Usize.max) :
    onion.inner.Collected.intro_point self text intro ⦃ r =>
      r.2.certs.val.length ≤ self.certs.val.length + 2 ⦄ := by
  unfold onion.inner.Collected.intro_point
  apply WP.spec_bind (section_required_tot _ _); intro r1 _
  cases r1
  case Err => early
  rename_i v1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (link_specifiers_tot text v1 ha hb); intro r2 _
  cases r2
  case Err => early
  rename_i v2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (ntor_key_tot _ text ha); intro r3 _
  cases r3
  case Err => early
  rename_i v3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (section_required_tot _ _); intro r4 _
  cases r4
  case Err => early
  rename_i v4
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (object_bytes_tot _ _ _); intro r5 _
  cases r5
  case Err => early
  rename_i v5
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (certified_tot _ _); intro r6 _
  cases r6
  case Err => early
  rename_i v6
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (signer_spec self v6)
  rintro ⟨r7, self1⟩ ⟨hc1, hi1⟩
  simp only [Std.uncurry_apply_pair] at hc1 hi1 ⊢
  cases r7
  case Err => early
  rename_i v7
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (ntor_key_tot _ text ha); intro r8 _
  cases r8
  case Err => early
  rename_i v8
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (section_required_tot _ _); intro r9 _
  cases r9
  case Err => early
  rename_i v9
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (object_bytes_tot _ _ _); intro r10 _
  cases r10
  case Err => early
  rename_i v10
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (certified_tot _ _); intro r11 _
  cases r11
  case Err => early
  rename_i v11
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (tot_weaken (AnonRpcTor.Proofs.OnionInner.edwards_y_spec v8)); intro o _
  obtain ⟨b, hb'⟩ := opt_ne_ex o v11.subject
  rw [hb', bind_ok]
  split
  · early
  apply WP.spec_bind (signer_spec self1 v11)
  rintro ⟨r12, self2⟩ ⟨hc2, hi2⟩
  simp only [Std.uncurry_apply_pair] at hc2 hi2 ⊢
  cases r12
  case Err => early
  rename_i v12
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hc2, hc1]; omega)); intro w1 hw1
  apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hw1, hc2, hc1]; simp; omega))
  intro w2 hw2
  have hl : w2.val.length = self.certs.val.length + 2 := by
    rw [hw2, hw1, hc2, hc1]; simp
  simp only [alloc.vec.Vec.len, onion.inner.INTRO_POINTS_MAX]
  split
  · rename_i hlt
    apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)); intro w3 _
    simp [WP.spec_ok, hl]
  · simp [WP.spec_ok, hl]

/-! ## The parser -/

/-- What the parser may still add to `certs`: what it holds, and two for an open point. -/
def W (p : onion.inner.Parser) : Nat :=
  p.collected.certs.val.length + (if p.intro.isSome then 2 else 0)

theorem W_some (p : onion.inner.Parser) (i : onion.inner.Intro) :
    W { p with intro := some i } = p.collected.certs.val.length + 2 := by simp [W]

theorem intro_rules_ex : ∃ a, onion.inner.INTRO_RULES = ok a := by
  unfold onion.inner.INTRO_RULES
  simp [onion.rules.Rule.new, onion.rules.Rule.impl.required, onion.rules.Rule.impl.args_min,
    onion.rules.Rule.impl.object, onion.rules.Rule.impl.repeat]

theorem header_rules_ex : ∃ a, onion.inner.HEADER_RULES = ok a := by
  unfold onion.inner.HEADER_RULES
  simp [onion.rules.Rule.new, onion.rules.Rule.impl.required, onion.rules.Rule.impl.args_min,
    onion.rules.Rule.impl.object, onion.rules.Rule.impl.repeat]

theorem close_spec (self : onion.inner.Parser) (text : Str) (ha : asciiBounded (nats (sv text)))
    (hb : 2 * (sv text).length + 257 ≤ Usize.max) (hw : W self ≤ 2 * (sv text).length) :
    onion.inner.Parser.close self text ⦃ r => r.2.intro = none ∧ W r.2 ≤ W self ⦄ := by
  unfold onion.inner.Parser.close
  cases hi : self.intro with
  | none =>
    simp only [core.option.Option.take]
    apply WP.spec_bind (section_finish_tot _); intro r1 _
    cases r1
    case Err => early <;> simp [W, hi]
    rename_i v1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (header_check_tot text _ _ ha (by omega)); intro r2 _
    cases r2
    case Err => early <;> simp [W, hi]
    rename_i v2
    simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, W, hi]
  | some intro =>
    simp only [core.option.Option.take]
    have hw' := hw
    simp only [W, hi, Option.isSome_some, ite_true] at hw'
    apply WP.spec_bind (section_finish_tot _); intro r1 _
    cases r1
    case Err => early <;> simp [W, hi]
    rename_i v1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (intro_point_spec self.collected text intro ha (by omega) (by omega))
    rintro ⟨r2, c⟩ hc
    simp only [WP.spec_ok, W, hi] at hc ⊢
    simp
    omega

theorem item_spec (self : onion.inner.Parser) (text : Str) (it : onion.rules.Item)
    (ha : asciiBounded (nats (sv text))) (hb : 2 * (sv text).length + 257 ≤ Usize.max)
    (hw : W self ≤ 2 * (sv text).length) :
    onion.inner.Parser.item self text it ⦃ r => W r.2 ≤ W self + 2 ⦄ := by
  unfold onion.inner.Parser.item
  apply WP.spec_bind (keyword_tot it text); intro k _
  have hne : ∃ b, core.cmp.PartialEq.ne.trait_default Str.Insts.CoreCmpPartialEqStr k
      onion.inner.INTRODUCTION_POINT_KEYWORD = ok b := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Str.Insts.CoreCmpPartialEqStr, str_eq_nats]
    try exact Classical.em _
  obtain ⟨b, hb'⟩ := hne
  rw [hb', bind_ok]
  split
  · cases hi : self.intro with
    | none =>
      simp only []
      apply WP.spec_mono (header_item_spec self text it ha)
      rintro ⟨r, p⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      simp only [W, h1, h2]
      omega
    | some intro =>
      simp only []
      apply WP.spec_bind (intro_add_tot intro text it ha)
      rintro ⟨r, i1⟩ _
      simp [WP.spec_ok, W, hi]
  · apply WP.spec_bind (close_spec self text ha hb hw)
    rintro ⟨r, p1⟩ ⟨hp1, hw1⟩
    dsimp only at hp1 hw1
    have e : W p1 = p1.collected.certs.val.length := by simp [W, hp1]
    simp only [Std.uncurry_apply_pair]
    cases r
    case Err => early <;> omega
    rename_i v
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨a, ha'⟩ := intro_rules_ex
    rw [ha', bind_ok]
    simp only [onion.rules.Section.new, bind_ok]
    apply WP.spec_bind (intro_add_tot _ text it ha)
    rintro ⟨r1, i1⟩ _
    simp only [Std.uncurry_apply_pair]
    cases r1
    case Err => early <;> omega
    rename_i v1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, W_some]
    omega

theorem finish_tot (self : onion.inner.Parser) (text : Str) (ha : asciiBounded (nats (sv text)))
    (hb : 2 * (sv text).length + 257 ≤ Usize.max) (hw : W self ≤ 2 * (sv text).length) :
    onion.inner.Parser.finish self text ⦃ _ => True ⦄ := by
  unfold onion.inner.Parser.finish
  apply WP.spec_bind (tot_weaken (close_spec self text ha hb hw))
  rintro ⟨r, p⟩ _
  simp only [Std.uncurry_apply_pair]
  cases r
  case Err => early
  rename_i v
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases p.checked <;> simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok]
  · early
  cases p.collected.signing_key <;> simp only [core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  · early
  cases p.collected.expires_s <;> simp only [core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  · early
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  split <;> simp [WP.spec_ok]

theorem parse_loop_tot (text : Str) (ha : asciiBounded (nats (sv text)))
    (hb : 2 * (sv text).length + 257 ≤ Usize.max) (items : onion.rules.Items)
    (parser : onion.inner.Parser) (ht : items.lexer.text = text) (hI : Inv items.lexer)
    (hf : items.failed = false) (hw : W parser ≤ 2 * items.lexer.position.val) :
    onion.inner.Inner.parse_loop text items parser ⦃ _ => True ⦄ := by
  unfold onion.inner.Inner.parse_loop
  apply loop.spec_decr_nat
    (fun (p : onion.rules.Items × onion.inner.Parser) => (sv text).length - p.1.lexer.position.val)
    (fun p => p.1.lexer.text = text ∧ Inv p.1.lexer ∧ p.1.failed = false ∧
      W p.2 ≤ 2 * p.1.lexer.position.val)
  · rintro ⟨its, p⟩ ⟨ht1, hI1, hf1, hw1⟩
    simp only [] at ht1 hI1 hf1 hw1 ⊢
    have hpl : its.lexer.position.val ≤ (sv text).length := by
      have := hI1.1; rw [ht1] at this; exact this
    unfold onion.inner.Inner.parse_loop.body
    apply WP.spec_bind (next_item_spec its hI1 (by rw [ht1]; exact ha) hf1)
    rintro ⟨o, its2⟩ ⟨ht2, hI2, hpos2, hcase⟩
    simp only [Std.uncurry_apply_pair]
    simp only [] at ht2 hI2 hpos2 hcase
    rw [ht1] at hcase
    split at hcase
    · rename_i hlt
      split at hcase
      · obtain ⟨rfl, _⟩ := hcase
        early
      · rename_i itm q hit
        obtain ⟨it', rfl, hiv, hq, hf2⟩ := hcase
        have hgt := itemAt_gt _ _ _ _ hit
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply WP.spec_bind (item_spec p text it' ha hb (by omega))
        rintro ⟨r, p1⟩ hw2
        simp only [Std.uncurry_apply_pair] at hw2 ⊢
        cases r
        case Err => early
        rename_i v
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        have hpl2 : its2.lexer.position.val ≤ (sv text).length := by
          have := hI2.1; rw [ht2, ht1] at this; exact this
        refine ⟨⟨ht2.trans ht1, hI2, hf2, by omega⟩, by omega⟩
    · obtain ⟨h1, h2⟩ := hcase
      rw [h1]
      simp only []
      apply WP.spec_bind (finish_tot p text ha hb (by omega))
      intro _ _
      simp [WP.spec_ok]
  · exact ⟨ht, hI, hf, hw⟩

/-- `Inner::parse` never panics on a second-layer plaintext: on every `str` whose length leaves
room for the parser's counters (`hb`), it returns, accepting or refusing. -/
theorem parse_tot (text : Str) (ha : asciiBounded (nats (sv text)))
    (hb : 2 * (sv text).length + 257 ≤ Usize.max) :
    onion.inner.Inner.parse text ⦃ _ => True ⦄ := by
  unfold onion.inner.Inner.parse
  apply WP.spec_bind (items_new_spec text)
  intro r hr
  split at hr
  · subst hr; early
  · obtain ⟨it, rfl, hf, ht, hp, hI⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨a, ha'⟩ := header_rules_ex
    rw [ha', bind_ok]
    simp only [onion.rules.Section.new, bind_ok]
    apply parse_loop_tot text ha hb it _ ht hI hf
    simp [W, hp, alloc.vec.Vec.new]

end AnonRpcTor.Proofs.OnionInnerTotal
