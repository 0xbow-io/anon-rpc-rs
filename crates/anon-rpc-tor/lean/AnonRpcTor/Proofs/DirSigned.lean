/-
The text a parsed consensus signs. `Consensus::parse` takes the signed text and each signature's
`keyword_and_separator` from the document (`StrIn`: a contiguous run of its bytes), and the
document is at most `CONSENSUS_LEN_MAX` (16 MiB) long, so the SHA-256 input is far below the
`2^64` bytes the hasher can count.
-/
import AnonRpcTor.Proofs.DirLexFrame
import AnonRpcTor.Proofs.DirVerify

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Dir

/-- `a`'s bytes are a contiguous run of `t`'s. -/
def StrIn (a t : Str) : Prop := a.val <:+: t.val

theorem strIn_refl (t : Str) : StrIn t t := List.infix_refl _

theorem strIn_trans {a b c : Str} (h1 : StrIn a b) (h2 : StrIn b c) : StrIn a c :=
  List.IsInfix.trans h1 h2

theorem strIn_length {a t : Str} (h : StrIn a t) : a.length ≤ t.length := by
  have := h.length_le
  simp only [Slice.length]
  exact this

theorem strIn_empty (h) (t : Str) : StrIn (toStr "" h) t := by
  unfold StrIn
  have : (toStr "" h).val = [] := by simp [toStr]
  rw [this]
  exact List.nil_infix

theorem strIn_strRange (s : Str) (a b : Nat) : StrIn (strRange s a b) s := by
  unfold StrIn strRange
  rw [Slice.from_val]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem strIn_strFrom (s : Str) (a : Nat) : StrIn (strFrom s a) s := by
  unfold StrIn strFrom
  rw [Slice.from_val]
  exact (List.drop_suffix _ _).isInfix

theorem get_range_in (s : Str) (r : core.ops.range.Range Std.Usize) :
    OkSpec (core.str.Str.get core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr s r)
      (fun o => ∀ x, o = some x → StrIn x s) := by
  simp only [core.str.Str.get,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
  split
  · exact okSpec_ok (by rintro x ⟨⟩; exact strIn_strRange _ _ _)
  · exact okSpec_ok (by rintro x ⟨⟩)

theorem get_to_in (s : Str) (r : core.ops.range.RangeTo Std.Usize) :
    OkSpec (core.str.Str.get core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr s r)
      (fun o => ∀ x, o = some x → StrIn x s) := by
  simp only [core.str.Str.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
  split
  · refine okSpec_ok ?_
    rintro x ⟨⟩
    unfold StrIn
    rw [Slice.from_val]
    exact (List.take_prefix _ _).isInfix
  · exact okSpec_ok (by rintro x ⟨⟩)

theorem text_since_in (l : dir.lex.Lexer) (s : Std.Usize) :
    OkSpec (dir.lex.Lexer.text_since l s) (fun x => StrIn x l.text) := by
  unfold dir.lex.Lexer.text_since
  refine okSpec_bind (get_range_in _ _) ?_
  intro o ho
  refine okSpec_ok ?_
  cases o with
  | none => exact strIn_empty (by rw [U32.max_eq]; decide +kernel) _
  | some x => exact ho x rfl

theorem peek_line_in (l : dir.lex.Lexer) :
    OkSpec (dir.lex.Lexer.peek_line_text l) (fun o => ∀ x, o = some x → StrIn x l.text) := by
  unfold dir.lex.Lexer.peek_line_text
  refine okSpec_bind (okSpec_any _) ?_
  intro _ _
  split
  · exact okSpec_ok (by rintro x ⟨⟩)
  · refine okSpec_bind (get_range_in _ _) ?_
    intro o ho
    refine okSpec_bind (okSpec_eq _) ?_
    intro s hs
    simp only [lift, ok.injEq] at hs
    subst hs
    refine okSpec_ok ?_
    rintro x ⟨⟩
    cases o with
    | none => exact strIn_empty (by rw [U32.max_eq]; decide +kernel) _
    | some y => exact ho y rfl

/-- The line of every item `next_item` takes is a run of the lexer's text. -/
theorem next_item_line (l : dir.lex.Lexer) :
    OkSpec (dir.lex.Lexer.next_item l)
      (fun x => x.2.text = l.text ∧ ∀ i, x.1 = .Ok (some i) → StrIn i.line l.text) := by
  unfold dir.lex.Lexer.next_item
  refine okSpec_bind (peek_line_in _) ?_
  intro o ho
  okgo

theorem keyword_and_separator_in (i : dir.lex.Item) :
    OkSpec (dir.lex.Item.keyword_and_separator i) (fun x => StrIn x i.line) := by
  unfold dir.lex.Item.keyword_and_separator
  refine okSpec_bind (okSpec_any _) (fun _ _ => okSpec_bind (okSpec_any _) (fun _ _ =>
    okSpec_bind (okSpec_any _) (fun _ _ => okSpec_bind (get_to_in _ _) ?_)))
  intro o ho
  refine okSpec_ok ?_
  cases o with
  | none => exact strIn_refl _
  | some x => exact ho x rfl

theorem signature_in (item : dir.lex.Item) :
    OkSpec (dir.consensus.signature item)
      (fun r => ∀ s, r = .Ok s → StrIn s.keyword_and_separator item.line) := by
  unfold dir.consensus.signature
  okgo [(keyword_and_separator_in _)]

theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) :
    OkSpec (alloc.vec.Vec.push v x) (fun v1 => v1.val = v.val ++ [x]) := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · exact okSpec_ok (by simp)
  · exact okSpec_fail


/-- One step of `section` keeps the text and every invariant of the section that its items keep,
given that an item's line is a run of the text. -/
theorem section_step_line {S : Type} (inst : dir.lex.Section S) (P : S → Prop)
    (hitem : ∀ s i, P s → StrIn i.line T → OkSpec (inst.item s i) (fun x => P x.2))
    (l : dir.lex.Lexer) (hl : l.text = T) (s : S) (hs : P s) :
    OkSpec (dir.lex.section_step inst l s) (fun x => x.2.1.text = l.text ∧ P x.2.2) := by
  subst hl
  unfold dir.lex.section_step
  okgo [(next_item_line _), (hitem _ _ (by assumption) (by simp_all))]

/-- `section` keeps the text and every invariant of the section that its items keep, given that
an item's line is a run of the text. -/
theorem section_line {S : Type} (inst : dir.lex.Section S) (P : S → Prop) (l : dir.lex.Lexer)
    (hitem : ∀ s i, P s → StrIn i.line l.text → OkSpec (inst.item s i) (fun x => P x.2))
    (s : S) (hs : P s) :
    OkSpec (dir.lex.section inst l s) (fun x => x.2.1.text = l.text ∧ P x.2.2) := by
  unfold dir.lex.section dir.lex.section_loop
  refine (okSpec_iff _ _).mpr ?_
  intro x hx
  obtain ⟨⟨t, i, i1, s1, o⟩, hl, h⟩ := bind_eq_ok hx
  change ok (o, ({ text := t, position := i, line_end := i1 } : dir.lex.Lexer), s1) = ok x at h
  rw [ok.injEq] at h
  subst h
  refine loop_partial
    (fun (x : dir.lex.Lexer × S × core.result.Result Unit dir.ParseError × Bool) =>
      x.1.text = l.text ∧ P x.2.1)
    (fun (y : Str × Std.Usize × Std.Usize × S × core.result.Result Unit dir.ParseError) =>
      y.1 = l.text ∧ P y.2.2.2.1) _ ?_ _ ⟨rfl, hs⟩ _ hl
  rintro ⟨lx, sx, ox, opx⟩ ⟨hx1, hx2⟩ r' hr'
  unfold dir.lex.section_loop.body at hr'
  cases opx with
  | false => simp at hr'; subst hr'; exact ⟨hx1, hx2⟩
  | true =>
    simp only [ite_true] at hr'
    obtain ⟨⟨r3, l3, s3⟩, h3, hr'⟩ := bind_eq_ok hr'
    obtain ⟨e3, p3⟩ := okSpec_of_eq (section_step_line inst P hitem lx hx1 sx hx2) h3
    simp only at e3 p3
    cases r3 with
    | Ok b =>
      cases b <;> simp at hr' <;> subst hr' <;> exact ⟨e3.trans hx1, p3⟩
    | Err e => simp at hr'; subst hr'; exact ⟨e3.trans hx1, p3⟩

/-- Every signature a section collects has its `keyword_and_separator` in the text. -/
def SigsIn (T : Str) (v : alloc.vec.Vec dir.consensus.Signature) : Prop :=
  ∀ s ∈ v.val, StrIn s.keyword_and_separator T

theorem signatures_item_in (T : Str) (S : dir.consensus.Signatures) (i : dir.lex.Item)
    (hS : SigsIn T S.found) (hi : StrIn i.line T) :
    OkSpec (dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.item S i)
      (fun x => SigsIn T x.2.found) := by
  unfold dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.item
  refine okSpec_bind (okSpec_any _) ?_
  intro b _
  split
  · exact okSpec_ok hS
  · dsimp only
    split
    · exact okSpec_ok hS
    · refine okSpec_bind (signature_in i) ?_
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
        · exact strIn_trans hsg hi
      · exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_ok hS)

theorem signatures_in (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.signatures l)
      (fun x => x.2.text = l.text ∧ ∀ v, x.1 = .Ok v → SigsIn l.text v) := by
  unfold dir.consensus.signatures
  refine okSpec_bind (section_line dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection
    (fun S => SigsIn l.text S.found) l
    (fun S i hS hi => signatures_item_in l.text S i hS hi) _ ?_) ?_
  · intro s hs; simp at hs
  · rintro ⟨r, l1, S⟩ ⟨h1, h2⟩
    simp only at h1 h2
    refine okSpec_bind (branch_ok _) ?_
    intro cf _
    split
    · exact okSpec_ok ⟨h1, by rintro v ⟨⟩; exact h2⟩
    · exact okSpec_bind (okSpec_eq _) (fun x hx => okSpec_ok ⟨h1, by
        intro v hv; subst hv; simp at hx⟩)

/-- `Header::finish` puts the body's signed text and signatures in the consensus. -/
theorem finish_keeps (h : dir.consensus.Header) (b : dir.consensus.Body) :
    OkSpec (dir.consensus.Header.finish h b)
      (fun r => ∀ c, r = .Ok c → c.signed = b.signed ∧ c.signatures = b.signatures) := by
  unfold dir.consensus.Header.finish
  okgo

set_option maxHeartbeats 1000000 in
/-- A consensus `parse_document` reads has its signed text and every signature's
`keyword_and_separator` in the lexer's text. -/
theorem parse_document_in (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.parse_document l)
      (fun x => x.2.text = l.text ∧ ∀ c, x.1 = .Ok c →
        StrIn c.signed l.text ∧ SigsIn l.text c.signatures) := by
  unfold dir.consensus.parse_document
  okgo [(text_since_in _ _), (signatures_in _), (finish_keeps _ _)]


theorem consensus_len_max (x : Std.Usize) (h : dir.CONSENSUS_LEN_MAX = ok x) :
    x.val ≤ 16 * 2 ^ 20 := by
  unfold dir.CONSENSUS_LEN_MAX at h
  have hb : (20#i32).val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with hn | hn <;> simp [hn]
  obtain ⟨hv, _⟩ := okSpec_of_eq (okSpec_of_spec
    (Usize.ShiftLeft_IScalar_spec 16#usize 20#i32 (by simp) hb)) h
  rw [hv]
  refine (Nat.mod_le _ _).trans ?_
  simp [Nat.shiftLeft_eq]

theorem len_ok (s : Str) : OkSpec (core.str.Str.len s) (fun i => i.val = s.length) :=
  okSpec_ok rfl

theorem new_text (t : Str) : OkSpec (dir.lex.Lexer.new t) (fun l => l.text = t) := by
  unfold dir.lex.Lexer.new
  exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_ok rfl)

theorem netdoc_parse_in (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc.parse_document l)
      (fun x => x.2.text = l.text ∧ ∀ c, x.1 = .Ok c →
        StrIn c.signed l.text ∧ SigsIn l.text c.signatures) := by
  unfold dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc.parse_document
  exact parse_document_in l

theorem parse_single_in (text : Str) (m : Std.Usize) :
    OkSpec (dir.lex.parse_single dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc text m)
      (fun r => ∀ c, r = .Ok c →
        StrIn c.signed text ∧ SigsIn text c.signatures ∧ text.length ≤ m.val) := by
  unfold dir.lex.parse_single
  refine okSpec_bind (len_ok _) ?_
  intro i hi
  split
  · exact okSpec_ok (by rintro c ⟨⟩)
  · rename_i hle
    have hlen : text.length ≤ m.val := by rw [← hi]; scalar_tac
    refine okSpec_bind (new_text _) ?_
    intro l hl
    refine okSpec_bind (netdoc_parse_in _) ?_
    rintro ⟨r, l1⟩ ⟨_, hr⟩
    rw [hl] at hr
    refine okSpec_bind (branch_ok _) ?_
    intro cf hcf
    split
    · rename_i v
      have hv := hr v (hcf v rfl)
      refine okSpec_bind (okSpec_any _) ?_
      intro _ _
      refine okSpec_bind (branch_ok _) ?_
      intro cf1 _
      split
      · split
        · exact okSpec_ok (by rintro c ⟨⟩; exact ⟨hv.1, hv.2, hlen⟩)
        · exact okSpec_ok (by rintro c ⟨⟩)
      · exact okSpec_from_residual _ (by intro e; simp)
    · exact okSpec_from_residual _ (by intro e; simp)

/-- A consensus `Consensus::parse` accepts has its signed text and every signature's
`keyword_and_separator` in the document, which is at most `CONSENSUS_LEN_MAX` (16 MiB) long. -/
theorem consensus_parse_in (text : Str) (c : dir.consensus.Consensus)
    (h : dir.consensus.Consensus.parse text = ok (.Ok c)) :
    StrIn c.signed text ∧ SigsIn text c.signatures ∧ text.length ≤ 16 * 2 ^ 20 := by
  unfold dir.consensus.Consensus.parse at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨h1, h2, h3⟩ := okSpec_of_eq (parse_single_in text m) h c rfl
  exact ⟨h1, h2, h3.trans (consensus_len_max m hm)⟩

/-- The text a signature of a parsed consensus covers is at most 32 MiB, far below the `2^64`
bytes SHA-256 counts. -/
theorem parsed_signed_small (text : Str) (c : dir.consensus.Consensus)
    (h : dir.consensus.Consensus.parse text = ok (.Ok c)) (s : dir.consensus.Signature)
    (hs : s ∈ c.signatures.val) : (signedText c s).length < 2 ^ 64 := by
  obtain ⟨h1, h2, h3⟩ := consensus_parse_in text c h
  have a1 := strIn_length h1
  have a2 := strIn_length (h2 s hs)
  simp only [Slice.length] at a1 a2 h3
  simp only [signedText, List.length_append]
  omega

/-- `SignatureCorrect` without the length premise: the SHA-256 digest is the SHA-256 of the
signed text outright. -/
def SignatureCorrectParsed (c : dir.consensus.Consensus)
    (certs : Slice dir.authcert.VerifiedAuthCert) (sig : dir.consensus.Signature) : Prop :=
  ∃ D : List Std.U8, ∃ k s, FirstHit (HasAlg c.signatures.val (algCode sig.algorithm))
      c.signatures.val.length (some k) ∧ c.signatures.val[k]? = some s ∧
    ((sig.algorithm = .Sha1 ∧ octs D = Sha1.Spec.Bytes.sha1 (octs (signedText c s))) ∨
      (sig.algorithm = .Sha256 ∧ octs D = Sha2.Spec.Bytes.sha256 (octs (signedText c s)))) ∧
    ∃ v ∈ certs.val, v.cert.fingerprint = sig.identity ∧
      v.signing_key_digest = sig.signing_key_digest ∧
      ∃ m, dir.der.RsaPublicKey.modulus v.cert.signing_key = ok m ∧
      ∃ len s1, dir.args.object_bytes sig.data (Array.to_slice (Array.repeat 512#usize 0#u8)) =
        ok (some len, s1) ∧ ∃ sg : Slice Std.U8, sg.val = s1.val.take len.val ∧
        Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed
          (RsaVerify.octKey m (Array.to_slice dir.der.EXPONENT)) (RsaVerify.oct D)
          (RsaVerify.oct sg.val) = .ok ()

theorem signature_correct_parsed (text : Str) (c : dir.consensus.Consensus)
    (hp : dir.consensus.Consensus.parse text = ok (.Ok c))
    (certs : Slice dir.authcert.VerifiedAuthCert) (sig : dir.consensus.Signature)
    (h : SignatureCorrect c certs sig) : SignatureCorrectParsed c certs sig := by
  obtain ⟨D, k, s, hk, hs, hd, hv⟩ := h
  have hmem : s ∈ c.signatures.val := List.mem_of_getElem? hs
  refine ⟨D, k, s, hk, hs, ?_, hv⟩
  rcases hd with hd | ⟨ha, hd⟩
  · exact Or.inl hd
  · exact Or.inr ⟨ha, hd (parsed_signed_small text c hp s hmem)⟩

/-- `verify_correct` for a consensus `Consensus::parse` read: the SHA-256 digests need no length
premise, since the parsed document bounds the signed text. -/
theorem verify_parsed_correct (text : Str) (c : dir.consensus.Consensus)
    (hp : dir.consensus.Consensus.parse text = ok (.Ok c))
    (certs : Slice dir.authcert.VerifiedAuthCert) (now : Std.U64)
    (h : dir.consensus.Consensus.verify c certs now = ok (.Ok ())) :
    ∃ ids, dir.authority.v3idents = ok ids ∧
      MajoritySigned ids.val (fun id => ∃ sig ∈ c.signatures.val, sig.identity = id ∧
        SignatureCorrectParsed c certs sig) ∧
      lifetime c.valid_after_s.val c.dist_delay_s.val c.valid_until_s.val now.val = .live := by
  obtain ⟨ids, hids, hm, hl⟩ := verify_correct c certs now h
  exact ⟨ids, hids, majoritySigned_mono _ _ _ (fun id ⟨sig, hs, hid, hc⟩ =>
    ⟨sig, hs, hid, signature_correct_parsed text c hp certs sig hc⟩) hm, hl⟩

end AnonRpcTor.Proofs.Dir
