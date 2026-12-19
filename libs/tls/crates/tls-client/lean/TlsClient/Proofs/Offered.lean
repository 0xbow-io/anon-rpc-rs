import TlsClient.Proofs.Messages

/-!
# The offered extensions (RFC 9846 section 4.2)

`checks::all_offered`: whether every extension of a block is of a type the client offered. The
checks on the server's first flight and the certificate list both use it.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.ChecksP

open TlsClient.CodecP
open TlsClient.MessageP
open Tls.Spec (ExtensionValue)

/-- The numbers of a list of `uint16` codes. -/
def nats (s : Slice Std.U16) : List Nat := s.val.map (·.val)

theorem contains16 (s : Slice Std.U16) (x : Std.U16) :
    core.slice.Slice.contains core.cmp.PartialEqU16 s x = ok ((nats s).contains x.val) := by
  rw [contains_eq _ (fun a b => decide (a = b)) (by
    intro a b; simp [core.cmp.impls.PartialEqU16.eq])]
  congr 1
  unfold nats
  rw [← any_map]
  congr 1
  funext y
  rw [decide_eq_decide]
  exact ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩

theorem is_offered_eq (s : Slice Std.U16) (t : Std.U16) (retry : Bool) :
    checks.is_offered s t retry =
      ok ((nats s).contains t.val || (retry && decide (t.val = Tls.Spec.ExtensionType.cookie))) := by
  unfold checks.is_offered
  rw [contains16]
  simp only [bind_ok]
  have hc : decide (t = messages.extension_type.COOKIE) =
      decide (t.val = Tls.Spec.ExtensionType.cookie) := by
    rw [decide_eq_decide]
    have hv : messages.extension_type.COOKIE.val = Tls.Spec.ExtensionType.cookie := by
      simp [messages.extension_type.COOKIE, Tls.Spec.ExtensionType.cookie]
    exact ⟨fun h => by rw [h, hv], fun h => UScalar.val_eq_imp _ _ (by rw [h, hv])⟩
  cases (nats s).contains t.val <;> cases retry <;> simp [hc]

/-- Section 4.3: every extension of a message was offered, a HelloRetryRequest's cookie aside. -/
def allOffered (offered : List Nat) (retry : Bool) (vs : List ExtensionValue) : Bool :=
  vs.all fun e => offered.contains e.type || (retry && decide (e.type = Tls.Spec.ExtensionType.cookie))

theorem all_offered_spec (k : Tls.Spec.MessageKind) (s : Slice Std.U16) (e : messages.Extensions)
    (vs : List ExtensionValue) (h : Holds k e vs) (retry : Bool) :
    checks.all_offered s e retry ⦃ b => b = allOffered (nats s) retry vs ⦄ := by
  unfold checks.all_offered checks.all_offered_loop
  have hl := h.len
  have hb := h.bound
  let P := fun t : Nat => (nats s).contains t ||
    (retry && decide (t = Tls.Spec.ExtensionType.cookie))
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val ≤ vs.length ∧
      (∀ j (hj : j < vs.length), j < i.val → P vs[j].type = true) ∧
      (∀ hi : i.val < vs.length, P vs[i.val].type = false))
  · apply loop.spec_decr_nat (fun i : Std.Usize => vs.length - i.val)
      (fun i => i.val ≤ vs.length ∧ ∀ j (hj : j < vs.length), j < i.val → P vs[j].type = true)
    · intro i ⟨hi, hj⟩
      unfold checks.all_offered_loop.body
      simp only [messages.Extensions.impl.len, messages.Extensions.kind, bind_ok]
      split
      · rename_i hlt
        have hlt' : i.val < vs.length := by scalar_tac
        obtain ⟨x, hx, hk, _⟩ := h.item i.val hlt'
        step with Array.index_usize_spec e.items i (by simp; omega) as ⟨y, hy⟩
        have hyx : y = x := by
          rw [List.getElem?_eq_getElem (by simp; omega)] at hx
          rw [hy]; simpa using hx
        rw [is_offered_eq]
        simp only [bind_ok, hyx, hk]
        cases hP : P vs[i.val].type with
        | true =>
          have hP' := hP
          simp only [P] at hP'
          rw [hP']
          simp only [ite_true]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          intro j hjl hji
          by_cases hji' : j = i.val
          · subst hji'; exact hP
          · exact hj j hjl (by omega)
        | false =>
          have hP' := hP
          simp only [P] at hP'
          rw [hP']
          simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          exact ⟨hi, hj, fun _ => hP⟩
      · rename_i hge
        simp only [WP.spec_ok]
        exact ⟨hi, hj, fun hi' => by exfalso; apply hge; scalar_tac⟩
    · exact ⟨Nat.zero_le _, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro i ⟨hi, hj, hn⟩
    simp only [messages.Extensions.impl.len, bind_ok, WP.spec_ok]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    unfold allOffered
    rw [List.all_eq_true]
    constructor
    · intro he v hv
      obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hv
      exact hj j hjl (by rw [he]; omega)
    · intro hall
      apply UScalar.val_eq_imp
      rw [hl]
      by_contra hne
      have hlt : i.val < vs.length := by omega
      have := hall _ (List.getElem_mem hlt)
      have h2 := hn hlt
      simp only [P] at h2
      rw [this] at h2; simp at h2

end TlsClient.ChecksP
