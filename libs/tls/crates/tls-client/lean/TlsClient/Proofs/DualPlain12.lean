import TlsClient.Proofs.DualPlain

/-!
# The TLS 1.2 client over the dual client's first records

The octets the dual client holds when a ServerHello chooses TLS 1.2 are plaintext records whose
first message ends in the last of them. The TLS 1.2 client stays in its first state until that
record, so it receives no application data from them (`plain_run12`).
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open Tls.Spec Tls.Spec.Tls12 TlsClient.InboxP

/-- `Plain`, with the records taken from the front. -/
inductive PlainC : List Std.U8 → List Std.U8 → Prop where
  | nil : PlainC [] []
  | cons {R z hz : List Std.U8} (hr : WholeRec R) (ht : typeOk (recType R)) (hl : recLen R ≤ 2 ^ 14)
      (hz' : PlainC z hz) : PlainC (R ++ z) ((if recType R = 22 then R.drop 5 else []) ++ hz)

theorem PlainC.snoc {W hs R : List Std.U8} (h : PlainC W hs) (hr : WholeRec R)
    (ht : typeOk (recType R)) (hl : recLen R ≤ 2 ^ 14) :
    PlainC (W ++ R) (hs ++ if recType R = 22 then R.drop 5 else []) := by
  induction h with
  | nil => simpa using PlainC.cons hr ht hl .nil
  | cons h1 h2 h3 _ ih => rw [List.append_assoc, List.append_assoc]; exact .cons h1 h2 h3 ih

theorem plainC_of {W hs : List Std.U8} (h : Plain W hs) : PlainC W hs := by
  induction h with
  | nil => exact .nil
  | snoc _ hr ht hl ih => exact ih.snoc hr ht hl

theorem plain12_ok {r : Record} {t : ContentType} {x : ByteArray} (h : plainRecord12 r = .ok (t, x)) :
    x = r.fragment ∧ t.code = r.type ∧ r.fragment.size ≤ 2 ^ 14 := by
  unfold plainRecord12 at h
  split at h
  · rename_i t' ht'
    split_ifs at h with hm
    · cases h
      have := List.find?_some ht'
      unfold maxPlaintextLength at hm
      exact ⟨rfl, by simpa using this, by omega⟩
  · cases h

theorem partial_prefix {p q : ByteArray} (h : IsPartial (p ++ q)) : IsPartial p := by
  by_cases h4 : p.size < 4
  · exact Or.inl h4
  have g : ∀ i, i < p.size → (p ++ q)[i]! = p[i]! := by
    intro i hi
    rw [getElem!_pos (p ++ q) i (by rw [ByteArray.size_append]; omega), getElem!_pos p i hi,
      ByteArray.getElem_append_left hi]
  rcases h with h | h
  · rw [ByteArray.size_append] at h; omega
  · rw [g 1 (by omega), g 2 (by omega), g 3 (by omega)] at h
    right
    rw [ByteArray.size_append] at h
    omega

variable {K : Type} {cfg : Config12 K}

theorem reads12_partial {c c' : Conn12} (hr : Reads12 cfg c c') (hp : IsPartial c.pending) :
    c' = c := by
  induction hr with
  | refl => rfl
  | message hc hpm hm fresh hs ih =>
    exfalso
    have e := ih
    subst e
    rw [hpm] at hp
    have := partial_prefix hp
    obtain ⟨h4, hl⟩ := hm
    rcases this with h | h <;> omega

theorem reads12_received {c c' : Conn12} (hr : Reads12 cfg c c') :
    c'.received = c.received ∧ c'.closed = c.closed := by
  induction hr with
  | refl => exact ⟨rfl, rfl⟩
  | message hc hpm hm fresh hs ih => exact ih

theorem code_lt (t : ContentType) : t.code < 256 := by cases t <;> decide

/-- The TLS 1.2 client over a prefix of the plaintext records `W ++ r`, whose first message ends
in `r`: no application data, and in its first state until `r`. -/
theorem plain_run12 {b : ByteArray} {c : Conn12} (hr : Run12 cfg b c) {W hs0 r : List Std.U8}
    (hpart : IsPartial (bs hs0)) (hrw : WholeRec r) :
    ∀ y, PlainC W hs0 → bs (W ++ r) = b ++ y → c.received = ByteArray.empty ∧
      (c.closed = true ∨ y = ByteArray.empty ∨
        (c.session = .waitServerHello ∧ ∃ W2 hs2, PlainC W2 hs2 ∧ y = bs (W2 ++ r) ∧
          bs hs0 = c.pending ++ bs hs2)) := by
  induction hr with
  | start =>
    intro y hp hy
    refine ⟨rfl, Or.inr (Or.inr ⟨rfl, W, hs0, hp, by rw [hy]; simp, by show bs hs0 = ByteArray.empty ++ bs hs0; rw [ByteArray.empty_append]⟩)⟩
  | @record b c c1 r1 hc0 ho hrc ih =>
    intro y hp hy
    obtain ⟨hrv, hq⟩ := ih (encodeRecord r1.type r1.version r1.fragment ++ y) hp
      (by rw [hy, ByteArray.append_assoc])
    rcases hq with hcl | he | ⟨hs, W2, hs2, hp2, hy2, hh⟩
    · rw [hcl] at ho; cases ho
    · exfalso
      have := congrArg ByteArray.size he
      rw [ByteArray.size_append, enc_size] at this
      simp at this
    have hkeys : c.keys = none := by unfold Conn12.keys; rw [hs]; rfl
    have hb : ∀ t x, openRecord12 c.keys r1 = .ok (t, x) →
        x = r1.fragment ∧ t.code = r1.type ∧ r1.fragment.size ≤ 2 ^ 14 := by
      intro t x h
      rw [hkeys] at h
      exact plain12_ok h
    obtain ⟨t, x, hop⟩ : ∃ t x, openRecord12 c.keys r1 = .ok (t, x) := by
      cases hrc <;> exact ⟨_, _, by assumption⟩
    obtain ⟨-, htc, hsz⟩ := hb _ _ hop
    have h256 : r1.type < 256 := by rw [← htc]; exact code_lt t
    have hl := congrArg ofBA hy2
    rw [ofBA_bs, ofBA_append] at hl
    cases hp2 with
    | nil =>
      obtain ⟨-, e2⟩ := rec_eq (z1 := []) (f := r1.fragment)
        (by rw [List.append_nil]; simpa using hl.symm) hrw h256 (by omega)
      have hy0 : y = ByteArray.empty := by rw [← bs_ofBA y, ← e2]; rfl
      cases hrc with
      | changeCipherSpec _ _ hs' => rw [hs] at hs'; cases hs'
      | handshake _ _ hreads _ =>
        obtain ⟨h1, -⟩ := reads12_received hreads
        exact ⟨by rw [h1]; exact hrv, Or.inr (Or.inl hy0)⟩
      | alert _ _ _ => exact ⟨hrv, Or.inr (Or.inl hy0)⟩
      | closeNotify _ _ _ => exact ⟨hrv, Or.inl rfl⟩
      | applicationData _ hn => rw [hs] at hn; cases hn
    | @cons R z hz hR hRt hRl hz' =>
      rw [List.append_assoc] at hl
      have hf := enc_facts r1.type r1.version r1.fragment h256 (by omega)
      obtain ⟨e1, e2⟩ := rec_eq (f := r1.fragment) hl.symm hR h256 (by omega)
      have hty : recType R = r1.type := by rw [e1]; exact hf.2.1
      have hdrop : R.drop 5 = ofBA r1.fragment := by rw [e1]; exact hf.2.2.2
      have hy' : y = bs (z ++ r) := by rw [← bs_ofBA y, ← e2]
      cases hrc with
      | changeCipherSpec _ _ hs' => rw [hs] at hs'; cases hs'
      | @handshake x' c' ho' _ hreads _ =>
        obtain ⟨hx', htc', -⟩ := hb _ _ ho'
        have h22 : recType R = 22 := by rw [hty, ← htc']; rfl
        rw [if_pos h22, hdrop, bs_append, bs_ofBA, ← hx'] at hh
        have hp' : IsPartial (c.pending ++ x') := by
          apply partial_prefix (q := bs hz)
          rw [ByteArray.append_assoc, ← hh]
          exact hpart
        have e := reads12_partial hreads hp'
        subst e
        refine ⟨hrv, Or.inr (Or.inr ⟨hs, z, hz, hz', hy', ?_⟩)⟩
        show bs hs0 = (c.pending ++ x') ++ bs hz
        rw [hh, ByteArray.append_assoc]
      | alert ho' _ _ =>
        obtain ⟨-, htc', -⟩ := hb _ _ ho'
        have h21 : recType R ≠ 22 := by rw [hty, ← htc']; decide
        rw [if_neg h21, List.nil_append] at hh
        exact ⟨hrv, Or.inr (Or.inr ⟨hs, z, hz, hz', hy', hh⟩)⟩
      | closeNotify _ _ _ => exact ⟨hrv, Or.inl rfl⟩
      | applicationData _ hn => rw [hs] at hn; cases hn
  | ignored hc0 hcl x ih =>
    intro y hp hy
    obtain ⟨hrv, -⟩ := ih (x ++ y) hp (by rw [hy, ByteArray.append_assoc])
    exact ⟨hrv, Or.inl hcl⟩

end TlsClient.DualP
