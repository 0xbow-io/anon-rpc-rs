/-
Where a parsed consensus's signed text sits (dir-spec section 3.4.1, `directory-signature`: the
signature covers the document from its initial `network-status-version` item). `Consensus::parse`
reads from the document's first octet, so the signed text is a prefix of the document, and each
signature's `keyword_and_separator` is `directory-signature ` on a line of it (`SigsKas`).

That the signed text ends at the first `directory-signature` line is `DirSignedContig`.
-/
import AnonRpcTor.Proofs.DirSigned
import AnonRpcTor.Proofs.DirKas

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc (asciiBounded)

theorem get_range_zero_prefix (s : Str) (e : Std.Usize) (z : Std.Usize) (hz : z.val = 0) :
    OkSpec (core.str.Str.get core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr s
      { start := z, «end» := e }) (fun o => ∀ x, o = some x → x.val <+: s.val) := by
  simp only [core.str.Str.get,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get]
  split
  · refine okSpec_ok ?_
    rintro x ⟨⟩
    unfold strRange
    rw [Slice.from_val, hz, List.drop_zero]
    exact List.take_prefix _ _
  · exact okSpec_ok (by rintro x ⟨⟩)

/-- `text_since` from the first octet is a prefix of the lexer's text. -/
theorem text_since_prefix (l : dir.lex.Lexer) (z : Std.Usize) (hz : z.val = 0) :
    OkSpec (dir.lex.Lexer.text_since l z) (fun x => x.val <+: l.text.val) := by
  unfold dir.lex.Lexer.text_since
  refine okSpec_bind (get_range_zero_prefix _ _ _ hz) ?_
  intro o ho
  refine okSpec_ok ?_
  cases o with
  | none =>
    simp only [core.option.Option.unwrap_or, toStr]
    rw [Slice.from_val]
    have e : "".toByteArray.toList = [] := by decide +kernel
    rw [e]
    exact List.nil_prefix
  | some x => exact ho x rfl

set_option maxHeartbeats 1000000 in
theorem parse_document_prefix (l : dir.lex.Lexer) (hz : l.position.val = 0) :
    OkSpec (dir.consensus.parse_document l)
      (fun x => x.2.text = l.text ∧ ∀ c, x.1 = .Ok c → c.signed.val <+: l.text.val) := by
  unfold dir.consensus.parse_document
  simp only [dir.lex.Lexer.impl.position, bind_ok]
  okgo [(text_since_prefix _ _ hz), (finish_keeps _ _)]

theorem netdoc_prefix (l : dir.lex.Lexer) (hz : l.position.val = 0) :
    OkSpec (dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc.parse_document l)
      (fun x => x.2.text = l.text ∧ ∀ c, x.1 = .Ok c → c.signed.val <+: l.text.val) := by
  unfold dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc.parse_document
  exact parse_document_prefix l hz

theorem new_pos (t : Str) :
    OkSpec (dir.lex.Lexer.new t) (fun l => l.text = t ∧ l.position.val = 0) := by
  unfold dir.lex.Lexer.new
  exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_ok ⟨rfl, rfl⟩)

/-- What a consensus `Consensus::parse` accepts signs: its signed text is a prefix of the
document, and each signature hashes after it `directory-signature` and the octet after it, from
a line of the document. -/
theorem consensus_signed_prefix (text : Str) (c : dir.consensus.Consensus)
    (ha : asciiBounded (nats text.val))
    (h : dir.consensus.Consensus.parse text = ok (.Ok c)) :
    c.signed.val <+: text.val ∧ SigsKas text c.signatures := by
  refine ⟨?_, consensus_parse_kas text c ha h⟩
  unfold dir.consensus.Consensus.parse at h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  refine okSpec_of_eq (p := fun r => ∀ c, r = .Ok c → c.signed.val <+: text.val) ?_ h c rfl
  unfold dir.lex.parse_single
  refine okSpec_bind (len_ok _) (fun _ _ => ?_)
  split
  · exact okSpec_ok (by rintro c ⟨⟩)
  · refine okSpec_bind (new_pos _) ?_
    rintro l ⟨hl, hz⟩
    refine okSpec_bind (netdoc_prefix _ hz) ?_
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
        · exact okSpec_ok (by rintro c ⟨⟩; exact hv)
        · exact okSpec_ok (by rintro c ⟨⟩)
      · exact okSpec_from_residual _ (by intro e; simp)
    · exact okSpec_from_residual _ (by intro e; simp)

end AnonRpcTor.Proofs.Dir
