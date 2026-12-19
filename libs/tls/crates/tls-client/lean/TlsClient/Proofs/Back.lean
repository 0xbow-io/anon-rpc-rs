import TlsClient.Proofs.Encode

/-!
# The ClientHello encoder hands its buffer back

A writer borrows the caller's buffer. Every writer call returns that same buffer to the caller, so
what `encode_client_hello` wrote is what `encode_hello` sends.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.EncodeP

open TlsClient.CodecP

theorem bind_ok_run {α β : Type} {m : Result α} {k : α → Result β} {y : β}
    (h : Std.bind m k = ok y) : ∃ a, m = ok a ∧ k a = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by rwa [bind_ok] at h⟩
  | vis i k => rw [bind_vis] at h; simp at h
  | div => rw [bind_div] at h; simp at h

/-- `backs` for a long body: each call's hand-back is undone in turn. -/
macro "backs_long" : tactic =>
  `(tactic| repeat' first
    | (with_reducible refine back_ok ?_
       intro v
       repeat first | rfl | refine ((by assumption : Back _) _).trans ?_)
    | (with_reducible_and_instances refine back_call (by back_known) ?_; intro _ _ _ _)
    | split
    | (with_reducible_and_instances refine back_bind ?_; intro _))

/-- The loop over a list's entries composes the entries' hand-backs. -/
theorem entries_loop_back {T : Type} {E : messages.Entry T} (hE : EntryBack E) (l : Slice T) :
    ∀ (n : Nat) (back : codec.Writer → Slice Std.U8) (w : codec.Writer) (i : Std.Usize)
      (res : core.result.Result Unit codec.Overflow) (y),
      l.length - i.val ≤ n → (∀ v, back v = v.out) →
      messages.write_entries_loop E back w l i res = ok y → ∀ s, y.2.2.2 s = s := by
  intro n
  induction n with
  | zero =>
    intro back w i res y hn hb h
    unfold messages.write_entries_loop at h
    rw [loop] at h
    obtain ⟨r, hr, h⟩ := bind_ok_run h
    simp only [uncurry_apply_pair] at hr
    unfold messages.write_entries_loop.body at hr
    obtain ⟨b, hb', hr⟩ := bind_ok_run hr
    split at hr
    · dsimp only at hr
      split at hr
      · rename_i hlt; exfalso; scalar_tac
      · simp only [ok.injEq] at hr; subst hr
        simp only [ok.injEq] at h; subst h
        intro s; exact hb _
    · simp only [ok.injEq] at hr; subst hr
      simp only [ok.injEq] at h; subst h
      intro s; exact hb _
  | succ n ih =>
    intro back w i res y hn hb h
    unfold messages.write_entries_loop at h
    rw [loop] at h
    obtain ⟨r, hr, h⟩ := bind_ok_run h
    simp only [uncurry_apply_pair] at hr
    unfold messages.write_entries_loop.body at hr
    obtain ⟨b, hb', hr⟩ := bind_ok_run hr
    split at hr
    · dsimp only at hr
      split at hr
      · rename_i hlt
        obtain ⟨t, _, hr⟩ := bind_ok_run hr
        obtain ⟨⟨r1, w1, b1⟩, hw1, hr⟩ := bind_ok_run hr
        have hb1 := hE t w _ hw1
        simp only [uncurry_apply_pair] at hr
        obtain ⟨i2, hi2, hr⟩ := bind_ok_run hr
        simp only [ok.injEq] at hr; subst hr
        have hi2 : i2.val = i.val + 1 := by
          have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          rw [hi2, WP.spec_ok] at hs; simpa using hs
        exact ih (fun w2 => back { out := (b1 w2).out, len := w.len }) w1 i2 r1 y (by omega)
          (fun v => (hb _).trans (hb1 v)) h
      · simp only [ok.injEq] at hr; subst hr
        simp only [ok.injEq] at h; subst h
        intro s; exact hb _
    · simp only [ok.injEq] at hr; subst hr
      simp only [ok.injEq] at h; subst h
      intro s; exact hb _

theorem entries_back {T : Type} {E : messages.Entry T} (hE : EntryBack E) (w : codec.Writer)
    (l : Slice T) : BackR (messages.write_entries E w l) := by
  intro x hx
  unfold messages.write_entries at hx
  obtain ⟨y, hy, hx⟩ := bind_ok_run hx
  have := entries_loop_back hE l _ _ w 0#usize (.Ok ()) y (le_refl _) (fun v => rfl) hy
  obtain ⟨s, i, res, b⟩ := y
  simp only [uncurry_apply_pair, ok.injEq] at hx
  subst hx
  intro v; exact this _

theorem list_back {T : Type} {E : messages.Entry T} (hE : EntryBack E) (w : codec.Writer)
    (l : Slice T) : BackR (messages.write_list E w l) := by
  unfold messages.write_list
  repeat' first
    | (refine back_ok ?_; intro v; simp_all only [Back]; done)
    | (refine back_call (entries_back hE _ _) ?_; intro _ _ _ _)
    | (refine back_call (by back_known) ?_; intro _ _ _ _)
    | split
    | (refine back_bind ?_; intro _)

macro_rules | `(tactic| back_known) => `(tactic| exact list_back u16_entry.back _ _)
macro_rules | `(tactic| back_known) => `(tactic| exact list_back name_entry.back _ _)
macro_rules | `(tactic| back_known) => `(tactic| exact list_back share_entry.back _ _)

theorem list_extension_back {T : Type} {E : messages.Entry T} (hE : EntryBack E) (w : codec.Writer)
    (t : Std.U16) (l : Slice T) : BackR (messages.write_list_extension E w t l) := by
  unfold messages.write_list_extension
  repeat' first
    | (refine back_ok ?_; intro v; simp_all only [Back]; done)
    | (refine back_call (list_back hE _ _) ?_; intro _ _ _ _)
    | (refine back_call (by back_known) ?_; intro _ _ _ _)
    | split
    | (refine back_bind ?_; intro _)

macro_rules | `(tactic| back_known) => `(tactic| exact list_extension_back u16_entry.back _ _ _)
macro_rules | `(tactic| back_known) => `(tactic| exact list_extension_back name_entry.back _ _ _)
macro_rules | `(tactic| back_known) => `(tactic| exact list_extension_back share_entry.back _ _ _)

set_option maxHeartbeats 2000000 in
theorem extensions_back (w : codec.Writer) (f : messages.ClientHelloFields) :
    BackR (messages.write_extensions w f) := by
  unfold messages.write_extensions
  backs_long

macro_rules | `(tactic| back_known) => `(tactic| exact extensions_back _ _)

set_option maxHeartbeats 2000000 in
theorem client_hello_back (w : codec.Writer) (f : messages.ClientHelloFields) :
    BackR (messages.encode_client_hello w f) := by
  unfold messages.encode_client_hello
  backs_long

end TlsClient.EncodeP
