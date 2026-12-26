/-
The outer document's signed text (rend-spec-v3 section 2.4, `hsdesc-outer.md`: "a signature of
all previous fields"): `Outer::parse` keeps as `signed` the text from the document's first octet
up to the `signature` item, unless the first line starts with the legacy `opt ` prefix, which the
signed text then leaves out.
-/
import AnonRpcTor.Proofs.OnionParse

open Aeneas Aeneas.Std Result anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.OnionNetdoc

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionNetdoc
open AnonRpcTor.Spec.Netdoc (ascii asciiBounded peekLine)
open AnonRpcTor.Proofs.Lexer (sv)

/-- The first item's keyword starts at the document's first octet, unless its line starts with
`opt `. -/
theorem itemAt_zero_start (T : List Nat) (it : Item) (q : Nat) (h : itemAt T 0 = .ok (it, q))
    (hopt : (ascii "opt ").isPrefixOf T = false) : it.keyword.start = 0 := by
  unfold itemAt at h
  split at h
  · cases h
  · rename_i line n hpk
    have hpre := peekLine_prefix _ _ _ hpk
    simp only [List.drop_zero] at hpre
    have hl : (ascii "opt ").isPrefixOf line = false := by
      cases e : (ascii "opt ").isPrefixOf line
      · rfl
      · have h1 : ascii "opt " <+: line := List.isPrefixOf_iff_prefix.mp e
        have : (ascii "opt ").isPrefixOf T = true :=
          List.isPrefixOf_iff_prefix.mpr (h1.trans hpre)
        rw [hopt] at this; cases this
    simp only [hl, Bool.false_eq_true, if_false] at h
    repeat' split at h
    all_goals (try cases h)
    all_goals first | rfl | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl)

theorem items_head_start (T : List Nat) (its : List Item) (f : Item)
    (h : items T = .ok its) (hf : its.head? = some f) (hopt : (ascii "opt ").isPrefixOf T = false) :
    f.keyword.start = 0 := by
  unfold items at h
  split at h
  · cases h
  rw [itemsFrom] at h
  split at h
  · split at h
    · cases h
    · rename_i it q hit
      have := itemAt_zero_start T it q hit hopt
      split at h
      · split at h
        · cases h
        · simp only [Except.ok.injEq] at h; subst h; simp at hf; subst hf; exact this
      · simp only [Except.ok.injEq] at h; subst h; simp at hf; subst hf; exact this
  · simp only [Except.ok.injEq] at h; subst h; simp at hf

/-- What `Outer::parse` signs: every octet of the document before the `signature` item, when the
first line does not start with `opt `. -/
theorem parse_signed (text : Str) (ha : asciiBounded (nats (sv text))) (o : onion.desc.Outer)
    (h : onion.desc.Outer.parse text = ok (.Ok o))
    (hopt : (ascii "opt ").isPrefixOf (nats (sv text)) = false) :
    ∃ its l, items (nats (sv text)) = .ok its ∧ its.getLast? = some l ∧
      l.kw (nats (sv text)) = ascii "signature" ∧
      nats (sv o.signed) = (nats (sv text)).take l.keyword.start := by
  obtain ⟨its, f, l, hits, -, hf, hl, -, hlk, hsg, -⟩ := parse_ok text ha o h
  refine ⟨its, l, hits, hl, hlk, ?_⟩
  rw [hsg, items_head_start _ _ _ hits hf hopt]
  simp [slice]

end AnonRpcTor.Proofs.OnionNetdoc
