/-
A consensus signature's `keyword_and_separator` (`src/dir/lex.rs`), which its digest covers after
the signed text, is exactly `directory-signature` and the octet after it on a line of the
document (dir-spec §3.4.1: "through the space after directory-signature").
-/
import AnonRpcTor.Proofs.DirArgs
import AnonRpcTor.Proofs.DirCertDigest

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

/-- An item's keyword is `keywordOf` of its line, and its arguments are the line after the
keyword and one octet, when that is a character boundary, else empty. -/
def KasShape (i : dir.lex.Item) : Prop :=
  keywordOf (nats i.line.val) = some (nats i.keyword.val) ∧
  (isCharBoundary i.line (i.keyword.val.length + 1) = true →
    i.args.val = i.line.val.drop (i.keyword.val.length + 1)) ∧
  (isCharBoundary i.line (i.keyword.val.length + 1) = false → i.args.val = [])

theorem next_item_kas (l : dir.lex.Lexer) :
    OkSpec (dir.lex.Lexer.next_item l) (fun x => ∀ i, x.1 = .Ok (some i) → KasShape i) := by
  unfold dir.lex.Lexer.next_item
  refine okSpec_bind (okSpec_any _) (fun o _ => ?_)
  split
  · exact okSpec_ok (by rintro i ⟨⟩)
  · rename_i line
    refine okSpec_bind (okSpec_of_spec (keyword_spec line)) (fun r hr => ?_)
    refine okSpec_bind (branch_ok _) (fun cf hcf => ?_)
    split
    · rename_i val
      have hrv := hcf val rfl
      subst hrv
      have hkw : keywordOf (nats line.val) = some (nats val.val) := by
        split at hr
        · cases hr
        · rename_i k hk
          obtain ⟨s, hs, hsk⟩ := hr
          cases hs
          rw [hk, hsk]
      refine okSpec_bind (okSpec_any _) (fun _ _ => ?_)
      refine okSpec_bind (okSpec_any _) (fun self1 _ => ?_)
      rw [show core.str.Str.len val = ok (Slice.len val) from rfl, bind_ok]
      refine okSpec_bind (add_one_val _) (fun i2 hi2 => ?_)
      simp only [core.str.Str.get,
        core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
      rw [str_len_val] at hi2
      have hK : ∀ (args : Str), (isCharBoundary line (val.val.length + 1) = true →
          args.val = line.val.drop (val.val.length + 1)) →
          (isCharBoundary line (val.val.length + 1) = false → args.val = []) →
          OkSpec (do
            let b ← dir.lex.Lexer.at_dash self1
            if b then do
              let (r1, self2) ← dir.lex.Lexer.object self1
              match r1 with
              | core.result.Result.Ok o2 =>
                ok (core.result.Result.Ok (some
                  ({ keyword := val, line, args, object := (some o2) } : dir.lex.Item)), self2)
              | core.result.Result.Err error => do
                let i3 ← core.str.Str.len self2.text
                let self3 ← dir.lex.Lexer.seek self2 i3
                ok (core.result.Result.Err error, self3)
            else
              ok (core.result.Result.Ok (some
                ({ keyword := val, line, args, object := none } : dir.lex.Item)), self1))
            (fun x => ∀ i, x.1 = .Ok (some i) → KasShape i) := by
        intro args h1 h2
        refine okSpec_bind (okSpec_any _) (fun b _ => ?_)
        split
        · refine okSpec_bind (okSpec_any _) ?_
          rintro ⟨r1, s2⟩ _
          rcases r1 with o2 | err
          · exact okSpec_ok (by rintro i ⟨⟩; exact ⟨hkw, h1, h2⟩)
          · exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_bind (okSpec_any _)
              (fun _ _ => okSpec_ok (by rintro i ⟨⟩)))
        · exact okSpec_ok (by rintro i ⟨⟩; exact ⟨hkw, h1, h2⟩)
      by_cases hb : isCharBoundary line i2.val = true
      · simp only [hb, ite_true, bind_ok, lift, core.option.Option.unwrap_or]
        exact hK _ (fun _ => by simp [strFrom, Slice.from_val, hi2])
          (fun h => by rw [← hi2, hb] at h; cases h)
      · simp only [hb, Bool.false_eq_true, ite_false, bind_ok, lift, core.option.Option.unwrap_or]
        exact hK _ (fun h => by rw [← hi2] at h; exact absurd h hb)
          (fun _ => by simp [toStr])
    · exact okSpec_bind (okSpec_eq _) (fun x hx => by
        obtain ⟨e, -, rfl⟩ := (from_residual_same _ _).mp hx
        exact okSpec_ok (by rintro i ⟨⟩))

theorem sub_val (x y : Std.Usize) : OkSpec (x - y) (fun z => z.val = x.val - y.val) := by
  refine (okSpec_iff _ _).mpr (fun z hz => ?_)
  have h := UScalar.sub_equiv x y
  rw [hz, Result.match.ok] at h
  omega

/-- For a well-formed line, the arguments are the line after the keyword and one octet. -/
theorem kas_args (i : dir.lex.Item) (hs : KasShape i) (ha : asciiBounded (nats i.line.val)) :
    i.args.val = i.line.val.drop (i.keyword.val.length + 1) := by
  obtain ⟨hkw, h1, h2⟩ := hs
  obtain ⟨-, -, hpre, hstop⟩ := keywordOf_some hkw
  have hkl : i.keyword.val.length ≤ i.line.val.length := by
    have := hpre.length_le; simpa [nats] using this
  cases hb : isCharBoundary i.line (i.keyword.val.length + 1)
  · rw [h2 hb]
    by_cases hlt : i.keyword.val.length < i.line.val.length
    · exfalso
      obtain ⟨x, hx⟩ : ∃ x, i.line.val[i.keyword.val.length]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      have hst := hstop x.val (by simp [nats, hx])
      have hx80 : x.val < 0x80 := by simp only [keywordStop, Bool.or_eq_true, beq_iff_eq] at hst; omega
      have := bnd_after i.line ha _ x hx hx80
      rw [hb] at this; cases this
    · rw [List.drop_eq_nil_of_le (by omega)]
  · exact h1 hb

/-- `keyword_and_separator` of a well-formed item: the line through the octet after the keyword. -/
theorem kas_eq (i : dir.lex.Item) (hs : KasShape i) (ha : asciiBounded (nats i.line.val)) :
    OkSpec (dir.lex.Item.keyword_and_separator i)
      (fun x => x.val = i.line.val.take (i.keyword.val.length + 1)) := by
  have hargs := kas_args i hs ha
  obtain ⟨hkw, -, -⟩ := hs
  obtain ⟨-, -, -, hstop⟩ := keywordOf_some hkw
  unfold dir.lex.Item.keyword_and_separator
  rw [show core.str.Str.len i.line = ok (Slice.len i.line) from rfl, bind_ok,
    show core.str.Str.len i.args = ok (Slice.len i.args) from rfl, bind_ok]
  refine okSpec_bind (sub_val _ _) (fun e he => ?_)
  rw [str_len_val, str_len_val] at he
  have hal : i.args.length = i.line.val.length - (i.keyword.val.length + 1) := by
    simp only [Slice.length, hargs, List.length_drop]
  have hev : e.val = min (i.keyword.val.length + 1) i.line.val.length := by
    rw [he, hal]; simp only [Slice.length]; omega
  have hcb : charBoundary i.line e.val = true := by
    by_cases hlt : i.keyword.val.length + 1 < i.line.val.length
    · have hk : i.keyword.val.length < i.line.val.length := by omega
      obtain ⟨x, hx⟩ : ∃ x, i.line.val[i.keyword.val.length]? = some x :=
        ⟨_, List.getElem?_eq_getElem hk⟩
      have hst := hstop x.val (by simp [nats, hx])
      have hx80 : x.val < 0x80 := by simp only [keywordStop, Bool.or_eq_true, beq_iff_eq] at hst; omega
      have hb := bnd_after i.line ha _ x hx hx80
      rw [hev, Nat.min_eq_left (by omega)]
      exact hb
    · rw [hev, Nat.min_eq_right (by omega)]
      simp [charBoundary, Slice.length]
  simp only [core.str.Str.get, core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
    hcb, ite_true, bind_ok, core.option.Option.unwrap_or]
  refine okSpec_ok ?_
  simp only [Slice.from_val, hev]
  rw [List.take_eq_take_iff]
  simp

theorem sig_val : nats (sv dir.consensus.SIGNATURE) = ascii "directory-signature" := by
  unfold dir.consensus.SIGNATURE sv; decide +kernel

/-- A signature's `keyword_and_separator` is the line through the octet after its keyword. -/
theorem signature_kas (item : dir.lex.Item) (hs : KasShape item)
    (ha : asciiBounded (nats item.line.val)) :
    OkSpec (dir.consensus.signature item) (fun r => ∀ s, r = .Ok s →
      s.keyword_and_separator.val = item.line.val.take (item.keyword.val.length + 1)) := by
  unfold dir.consensus.signature
  okgo [(kas_eq _ hs ha)]

/-- Every signature collected is `directory-signature` and the octet after it, on a line of the
text. -/
def SigsKas (T : Str) (v : alloc.vec.Vec dir.consensus.Signature) : Prop :=
  ∀ s ∈ v.val, ∃ L : Str, StrIn L T ∧
    keywordOf (nats L.val) = some (ascii "directory-signature") ∧
    s.keyword_and_separator.val = L.val.take 20

theorem signatures_item_kas (T : Str) (ha : asciiBounded (nats T.val))
    (S : dir.consensus.Signatures) (i : dir.lex.Item)
    (hS : SigsKas T S.found) (hi : StrIn i.line T) (hk : KasShape i) :
    OkSpec (dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.item S i)
      (fun x => SigsKas T x.2.found) := by
  unfold dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.item
  rw [str_ne_eq, bind_ok]
  by_cases hsig : sv i.keyword = sv dir.consensus.SIGNATURE
  · simp only [hsig, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    have hal : asciiBounded (nats i.line.val) := asciiBounded_infix hi ha
    have hlen : i.keyword.val.length = 19 := by
      have := congrArg List.length (congrArg nats hsig)
      rw [sig_val] at this
      simp only [nats, sv, List.length_map] at this
      rw [this]; rfl
    split
    · exact okSpec_ok hS
    · refine okSpec_bind (signature_kas i hk hal) ?_
      intro r hr
      refine okSpec_bind (branch_ok _) ?_
      intro cf hcf
      split
      · rename_i sg
        have hsg := hr sg (hcf sg rfl)
        refine okSpec_bind (push_ok _ _) ?_
        intro v hv
        refine okSpec_ok ?_
        intro s hs
        simp only [hv, List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact hS s hs
        · refine ⟨i.line, hi, ?_, ?_⟩
          · rw [hk.1]; congr 1; rw [← sig_val]; exact congrArg nats hsig
          · rw [hsg, hlen]
      · exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_ok hS)
  · simp only [hsig, not_false_eq_true, decide_true, ite_true]
    exact okSpec_ok hS

/-- One step of `section` keeps the text and every invariant of the section that its items keep,
given that an item's line is a run of the text and well-formed. -/
theorem section_step_kas {S : Type} (inst : dir.lex.Section S) (P : S → Prop) (T : Str)
    (hitem : ∀ s i, P s → StrIn i.line T → KasShape i → OkSpec (inst.item s i) (fun x => P x.2))
    (l : dir.lex.Lexer) (hl : l.text = T) (s : S) (hs : P s) :
    OkSpec (dir.lex.section_step inst l s) (fun x => x.2.1.text = l.text ∧ P x.2.2) := by
  subst hl
  unfold dir.lex.section_step
  refine okSpec_bind (okSpec_any _) (fun r _ => ?_)
  refine okSpec_bind (branch_ok _) (fun cf _ => ?_)
  split
  · split
    · exact okSpec_ok ⟨rfl, hs⟩
    · refine okSpec_bind (okSpec_any _) (fun b _ => ?_)
      split
      · exact okSpec_ok ⟨rfl, hs⟩
      · refine okSpec_bind (okSpec_and (next_item_line l) (next_item_kas l)) ?_
        rintro ⟨r1, l1⟩ ⟨⟨ht1, hin⟩, hks⟩
        simp only at ht1 hin hks
        refine okSpec_bind (branch_ok _) (fun cf1 hcf1 => ?_)
        split
        · rename_i v
          have hv := hcf1 v rfl
          split
          · exact okSpec_ok ⟨ht1, hs⟩
          · rename_i i
            refine okSpec_bind (hitem s i hs (hin i (by rw [hv])) (hks i (by rw [hv]))) ?_
            rintro ⟨r2, s2⟩ hp
            refine okSpec_bind (branch_ok _) (fun cf2 _ => ?_)
            split
            · exact okSpec_ok ⟨ht1, hp⟩
            · exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_ok ⟨ht1, hp⟩)
        · exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_ok ⟨ht1, hs⟩)
  · exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_ok ⟨rfl, hs⟩)

theorem section_kas {S : Type} (inst : dir.lex.Section S) (P : S → Prop) (l : dir.lex.Lexer)
    (hitem : ∀ s i, P s → StrIn i.line l.text → KasShape i →
      OkSpec (inst.item s i) (fun x => P x.2))
    (s : S) (hs : P s) :
    OkSpec (dir.lex.section inst l s) (fun x => x.2.1.text = l.text ∧ P x.2.2) :=
  okSpec_mono (section_gen inst (fun l' s' _ _ => l'.text = l.text ∧ P s')
    (fun l' s' _ => l'.text = l.text ∧ P s')
    (fun l' s' out ⟨h1, h2⟩ => okSpec_mono (section_step_kas inst P l.text hitem l' h1 s' h2)
      (fun x ⟨e1, e2⟩ => by
        rcases x with ⟨r, l'', s''⟩
        simp only at e1 e2
        rcases r with (_ | _) | e
        · exact ⟨e1.trans h1, e2⟩
        · exact ⟨e1.trans h1, e2⟩
        · exact ⟨e1.trans h1, e2⟩))
    (fun _ _ _ h => h) l s ⟨rfl, hs⟩) (fun _ h => h)

theorem signatures_kas (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.signatures l)
      (fun x => x.2.text = l.text ∧ ∀ v, x.1 = .Ok v → asciiBounded (nats l.text.val) →
        SigsKas l.text v) := by
  by_cases ha : asciiBounded (nats l.text.val)
  swap
  · exact okSpec_mono (signatures_frame l) (fun x hx => ⟨hx, fun _ _ h => absurd h ha⟩)
  refine okSpec_mono (p := fun x => x.2.text = l.text ∧ ∀ v, x.1 = .Ok v → SigsKas l.text v) ?_
    (fun x ⟨h1, h2⟩ => ⟨h1, fun v hv _ => h2 v hv⟩)
  unfold dir.consensus.signatures
  refine okSpec_bind (section_kas dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection
    (fun S => SigsKas l.text S.found) l
    (fun S i hS hi hk => signatures_item_kas l.text ha S i hS hi hk) _ ?_) ?_
  · intro s hs; simp at hs
  · rintro ⟨r, l1, S⟩ ⟨h1, h2⟩
    simp only at h1 h2
    refine okSpec_bind (branch_ok _) ?_
    intro cf _
    split
    · exact okSpec_ok ⟨h1, by rintro v ⟨⟩; exact h2⟩
    · exact okSpec_bind (okSpec_eq _) (fun x hx => okSpec_ok ⟨h1, by
        intro v hv; subst hv; simp at hx⟩)

set_option maxHeartbeats 1000000 in
theorem parse_document_kas (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.parse_document l)
      (fun x => x.2.text = l.text ∧ ∀ c, x.1 = .Ok c → asciiBounded (nats l.text.val) →
        SigsKas l.text c.signatures) := by
  unfold dir.consensus.parse_document
  okgo [(text_since_in _ _), (signatures_kas _), (finish_keeps _ _)]

theorem netdoc_kas (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc.parse_document l)
      (fun x => x.2.text = l.text ∧ ∀ c, x.1 = .Ok c → asciiBounded (nats l.text.val) →
        SigsKas l.text c.signatures) := by
  unfold dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc.parse_document
  exact parse_document_kas l

/-- Every signature of a consensus `Consensus::parse` accepts covers, after the signed text,
`directory-signature` and the octet after it on a line of the document. -/
theorem consensus_parse_kas (text : Str) (c : dir.consensus.Consensus)
    (ha : asciiBounded (nats text.val))
    (h : dir.consensus.Consensus.parse text = ok (.Ok c)) : SigsKas text c.signatures := by
  unfold dir.consensus.Consensus.parse at h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  refine okSpec_of_eq (p := fun r => ∀ c, r = .Ok c → SigsKas text c.signatures) ?_ h c rfl
  unfold dir.lex.parse_single
  refine okSpec_bind (len_ok _) (fun _ _ => ?_)
  split
  · exact okSpec_ok (by rintro c ⟨⟩)
  · refine okSpec_bind (new_text _) ?_
    intro l hl
    refine okSpec_bind (netdoc_kas _) ?_
    rintro ⟨r, l1⟩ ⟨_, hr⟩
    rw [hl] at hr
    refine okSpec_bind (branch_ok _) ?_
    intro cf hcf
    split
    · rename_i v
      have hv := hr v (hcf v rfl) ha
      refine okSpec_bind (okSpec_any _) ?_
      intro _ _
      refine okSpec_bind (branch_ok _) ?_
      intro cf1 _
      split
      · split
        · exact okSpec_ok (by rintro c ⟨⟩; exact hv)
        · exact okSpec_ok (by rintro c ⟨⟩)
      · exact okSpec_from_residual _ (by intro e; simp)
    · exact okSpec_from_residual _ (by intro e; simp)

end AnonRpcTor.Proofs.Dir
