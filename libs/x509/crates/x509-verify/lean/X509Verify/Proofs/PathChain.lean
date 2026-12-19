import X509Verify.Proofs.PathGraph

/-!
# The partial chain of the search

A `Chain` holds certificate indices and a bit per encoding on it. These theorems say that its
operations are the specification's on a list of certificates, the end entity first.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

theorem max_chain : path.MAX_CHAIN = ok 7#usize := by
  unfold path.MAX_CHAIN
  simp only [path.MAX_PATH_INTERMEDIATES]
  have h : ((1#usize : Std.Usize) + 6#usize) ⦃ z => z.val = 7 ⦄ := by
    step as ⟨z, hz⟩
    simpa using hz
  obtain ⟨z, h1, h2⟩ := spec_returns h
  rw [h1, show z = 7#usize from UScalar.eq_of_val_eq h2]

theorem and_not_bit (a b : Std.U32) (k : Nat) :
    (a &&& ~~~b).val.testBit k = (a.val.testBit k && !b.val.testBit k) := by
  have h : ∀ (x : Std.U32), x.val.testBit k = x.bv.getLsbD k := fun x => rfl
  rw [h, h, h]
  change (a.bv &&& ~~~b.bv).getLsbD k = _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hk : k < 32
  · rw [decide_eq_true (by simpa using hk)]; simp
  · rw [show a.bv.getLsbD k = false from BitVec.getLsbD_of_ge _ _ (by simpa using hk)]; simp

theorem forall₂_left {α β : Type} {R : α → β → Prop} : ∀ {a : List α} {b : List β}
    {a' : List α} {b' : List β}, List.Forall₂ R (a ++ a') (b ++ b') → a.length = b.length →
    List.Forall₂ R a b
  | [], [], _, _, _, _ => .nil
  | _ :: _, _ :: _, _, _, .cons h t, hl => .cons h (forall₂_left t (by simpa using hl))

/-- The chain `c` holds the certificates `ps`, at the indices `is`. -/
structure ChainOk (all : List Parsed) (c : path.Chain) (is : List Std.Usize) (ps : List Parsed) :
    Prop where
  len : c.len.val = is.length
  small : is.length ≤ 7
  rel : List.Forall₂ (fun (i : Std.Usize) (p : Parsed) => all[i.val]? = some p) is ps
  certs : ∀ (k : Nat) (i : Std.Usize), is[k]? = some i →
    ∃ f, c.frames.val[k]? = some f ∧ f.cert = i
  used : ∀ d, c.used.val.testBit d = decide (∃ p ∈ ps, firstOf all p = d)
  distinct : (ps.map (firstOf all)).Nodup
  head : ∀ p, ps.head? = some p → all[0]? = some p

/-- The next certificate that frame `k` tries. -/
def NextAt (c : path.Chain) (k n : Nat) : Prop :=
  ∃ f, c.frames.val[k]? = some f ∧ f.next.val = n

/-- Whether the search goes from a chain that ends at `cur` to `i`. -/
def wanted (chain : List Parsed) (cur i : Parsed) : Bool :=
  issuedBy i cur && !(chain.any (·.cert.encoding == i.cert.encoding))

theorem first_lt {all : List Parsed} {p : Parsed} (h : p ∈ all) : firstOf all p < all.length :=
  List.findIdx_lt_length_of_exists ⟨p, h, by simp⟩

theorem first_inj {all : List Parsed} {p q : Parsed} (hp : p ∈ all) (hq : q ∈ all) :
    firstOf all p = firstOf all q ↔ p.cert.encoding = q.cert.encoding := by
  constructor
  · intro h
    have h1 := List.findIdx_getElem (w := first_lt hp)
    have h2 := List.findIdx_getElem (w := first_lt hq)
    unfold firstOf at h
    simp only [beq_iff_eq] at h1 h2
    rw [← h1, ← h2]
    congr 3
  · intro h
    unfold firstOf
    rw [h]

theorem ChainOk.mem {all : List Parsed} {c : path.Chain} {is : List Std.Usize} {ps : List Parsed}
    (h : ChainOk all c is ps) {p : Parsed} (hp : p ∈ ps) : p ∈ all := by
  obtain ⟨i, -, hi⟩ := (forall₂_mem h.rel).2 p hp
  exact List.mem_of_getElem? hi

/-- The certificate at the chain's last index. -/
theorem ChainOk.last {all : List Parsed} {c : path.Chain} {is : List Std.Usize} {ps : List Parsed}
    (h : ChainOk all c is ps) {cur : Parsed} (hcur : ps.getLast? = some cur) {i : Std.Usize}
    (hi : is[is.length - 1]? = some i) : all[i.val]? = some cur := by
  have := List.forall₂_iff_get.mp h.rel
  have hll := this.1
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have h2 := this.2 (is.length - 1) (by omega) (by omega)
  simp only [List.get_eq_getElem] at h2
  rw [List.getElem?_eq_getElem (by omega)] at hi
  cases hi
  rw [List.getLast?_eq_getElem?, ← hll, List.getElem?_eq_getElem (by omega)] at hcur
  cases hcur
  exact h2

/-- A certificate is unused exactly when the chain holds none with its encoding. -/
theorem ChainOk.unused {all : List Parsed} {c : path.Chain} {is : List Std.Usize}
    {ps : List Parsed} (h : ChainOk all c is ps) {q : Parsed} (hq : q ∈ all) :
    c.used.val.testBit (firstOf all q) = ps.any (·.cert.encoding == q.cert.encoding) := by
  rw [h.used, Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, by simpa using (first_inj (h.mem hp) hq).mp he⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, (first_inj (h.mem hp) hq).mpr (by simpa using he)⟩

theorem chain_new_spec {all : List Parsed} {ee : Parsed} (h : all[0]? = some ee) :
    path.Chain.new ⦃ c => ChainOk all c [0#usize] [ee] ∧ NextAt c 0 1 ⦄ := by
  unfold path.Chain.new
  simp only [WP.spec_ok]
  have h0 : firstOf all ee = 0 := by
    cases all with
    | nil => cases h
    | cons a l => cases h; simp [firstOf, List.findIdx_cons]
  refine ⟨⟨rfl, by simp, .cons h .nil, ?_, ?_, by simp, by simpa using h⟩, ⟨_, by simp; rfl, rfl⟩⟩
  · intro k i hk
    cases k with
    | zero => cases hk; exact ⟨_, by simp; rfl, rfl⟩
    | succ k => simp at hk
  · intro d
    have : (1#u32 : Std.U32).val = 2 ^ 0 := rfl
    rw [this, Nat.testBit_two_pow]
    exact decide_eq_decide.mpr (by simp [h0])

theorem chain_push_spec {g : path.Graph} {all : List Parsed} {anchors : List TrustAnchor}
    (hg : GraphOk g all anchors) {c : path.Chain} {is : List Std.Usize} {ps : List Parsed}
    (h : ChainOk all c is ps) (hne : is ≠ []) (hl : is.length < 7) (j : Std.Usize) {q : Parsed}
    (hj : all[j.val]? = some q) (hu : ps.any (·.cert.encoding == q.cert.encoding) = false) :
    path.Chain.push c g j ⦃ c' => ChainOk all c' (is ++ [j]) (ps ++ [q]) ∧
      NextAt c' is.length 1 ∧ ∀ k < is.length, c'.frames.val[k]? = c.frames.val[k]? ⦄ := by
  have hlen := h.len
  have hl7 : c.len.val < (7#usize : Std.Usize).val := by simp; omega
  have hq : q ∈ all := List.mem_of_getElem? hj
  obtain ⟨d, hd1, hd2⟩ := (hg.node _ _ hj).canonical
  have hsm := hg.small
  have hfl := first_lt hq
  unfold path.Chain.push
  rw [array_set _ _ _ hl7]
  simp only [bind_ok]
  refine WP.spec_bind (usize_succ (n := 7#usize) hl7) ?_
  intro n hn
  rw [array_get hd1]
  simp only [bind_ok]
  refine WP.spec_bind (shl_one d (by omega)) ?_
  intro b hb
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨⟨by simp; omega, by simp; omega, List.rel_append h.rel (.cons hj .nil), ?_, ?_, ?_, ?_⟩,
    ⟨_, by rw [set_get _ _ _ _ hl7, ite_eq_left hlen.symm], rfl⟩, ?_⟩
  · intro k i hk
    rw [set_get _ _ _ _ hl7]
    rw [List.getElem?_append] at hk
    split at hk
    · rw [ite_eq_right (by omega)]
      exact h.certs k i hk
    · have : k = c.len.val := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hk
        cases hk
      rw [ite_eq_left this]
      rw [this, hlen, Nat.sub_self] at hk
      cases hk
      exact ⟨_, rfl, rfl⟩
  · intro e
    rw [UScalar.val_or, Nat.testBit_or, h.used, hb, hd2, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨p, hp, he⟩ | he)
      · exact ⟨p, Or.inl hp, he⟩
      · exact ⟨q, Or.inr rfl, he.symm⟩
    · rintro ⟨p, hp | rfl, he⟩
      · exact Or.inl ⟨p, hp, he⟩
      · exact Or.inr he.symm
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.distinct, by simp, ?_⟩
    intro a ha b hb' hab
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    rw [hb', first_inj (h.mem hp) hq] at hab
    rw [List.any_eq_false] at hu
    exact hu p hp (by simpa using hab)
  · intro p hp
    refine h.head p ?_
    cases ps with
    | nil => exact absurd (List.length_eq_zero_iff.mp h.rel.length_eq) hne
    | cons a l => exact hp
  · intro k hk
    rw [set_get _ _ _ _ hl7, ite_eq_right (by omega)]

theorem chain_pop_spec {g : path.Graph} {all : List Parsed} {anchors : List TrustAnchor}
    (hg : GraphOk g all anchors) {c : path.Chain} {is : List Std.Usize} {ps : List Parsed}
    (h : ChainOk all c is ps) (hl : is ≠ []) :
    path.Chain.pop c g ⦃ c' => ChainOk all c' is.dropLast ps.dropLast ∧
      ∀ k < is.length - 1, c'.frames.val[k]? = c.frames.val[k]? ⦄ := by
  have hlen := h.len
  have hpos := List.length_pos_iff.mpr hl
  have hps : ps ≠ [] := by
    intro e; have := h.rel.length_eq; rw [e] at this; simp at this; exact hl this
  obtain ⟨is', i, rfl⟩ : ∃ l i, is = l ++ [i] := ⟨_, _, (List.dropLast_append_getLast hl).symm⟩
  obtain ⟨ps', p, rfl⟩ : ∃ l i, ps = l ++ [i] := ⟨_, _, (List.dropLast_append_getLast hps).symm⟩
  have hll : is'.length = ps'.length := by simpa using h.rel.length_eq
  have hrel := h.rel
  have hip : all[i.val]? = some p := by
    have := forall₂_split hrel hll
    cases this with | cons h _ => exact h
  obtain ⟨f, hf1, hf2⟩ := h.certs is'.length i (by simp)
  obtain ⟨d, hd1, hd2⟩ := (hg.node _ _ hip).canonical
  have hsm := hg.small
  have hp : p ∈ all := List.mem_of_getElem? hip
  have hfl := first_lt hp
  unfold path.Chain.pop
  step as ⟨n, hn⟩
  have hn : n.val = is'.length := by simp at hlen; omega
  rw [array_get (by rw [hn]; exact hf1)]
  simp only [bind_ok]
  rw [hf2, array_get hd1]
  simp only [bind_ok]
  refine WP.spec_bind (shl_one d (by omega)) ?_
  intro b hb
  simp only [lift, bind_ok, WP.spec_ok, List.dropLast_concat]
  have hnd := h.distinct
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨⟨hn, by have := h.small; simp at this; omega, ?_, ?_, ?_, hnd.1, ?_⟩, fun _ _ => trivial⟩
  · exact forall₂_left hrel hll
  · intro k j hk
    exact h.certs k j (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk)
  · intro e
    rw [and_not_bit, h.used, hb, hd2, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton,
      Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨q, hq | rfl, he⟩, hne⟩
      · exact ⟨q, hq, he⟩
      · exact absurd he.symm hne
    · rintro ⟨q, hq, he⟩
      refine ⟨⟨q, Or.inl hq, he⟩, fun e2 => ?_⟩
      exact hnd.2.2 _ (List.mem_map_of_mem hq) (firstOf all p) (by simp) (by rw [he, e2])
  · intro r hr
    refine h.head r ?_
    cases ps' with
    | nil => cases hr
    | cons a l => exact hr

/-- **`Chain::next_issuer`** gives the next certificate the specification's search visits. -/
theorem next_issuer_spec {g : path.Graph} {all : List Parsed} {anchors : List TrustAnchor}
    (hg : GraphOk g all anchors) {c : path.Chain} {is : List Std.Usize} {ps : List Parsed}
    (h : ChainOk all c is ps) (hl : is ≠ []) {cur : Parsed} (hcur : ps.getLast? = some cur)
    {next : Nat} (hn : NextAt c (is.length - 1) next) (h1 : 1 ≤ next) :
    path.Chain.next_issuer c g ⦃ x => match x.1 with
      | none => x.2 = c ∧ (is.length = 7 ∨
          ∀ (j : Nat) (q : Parsed), next ≤ j → all[j]? = some q → wanted ps cur q = false)
      | some j => is.length < 7 ∧ next ≤ j.val ∧ (∃ q, all[j.val]? = some q ∧
          wanted ps cur q = true) ∧ (∀ (k : Nat) (q : Parsed), next ≤ k → k < j.val →
            all[k]? = some q → wanted ps cur q = false) ∧
          ChainOk all x.2 is ps ∧ NextAt x.2 (is.length - 1) (j.val + 1) ∧
          ∀ k < is.length - 1, x.2.frames.val[k]? = c.frames.val[k]? ⦄ := by
  have hlen := h.len
  have hpos := List.length_pos_iff.mpr hl
  have hsmall := h.small
  have hgl := hg.len
  have hgs := hg.small
  unfold path.Chain.next_issuer
  simp only [max_chain, bind_ok]
  by_cases h7 : c.len = 7#usize
  · rw [ite_eq_left h7]
    simp only [WP.spec_ok, true_and]
    left; rw [← hlen, h7]; rfl
  rw [ite_eq_right h7]
  have hlt : is.length < 7 := by
    have : c.len.val ≠ 7 := fun e => h7 (UScalar.eq_of_val_eq e)
    omega
  step as ⟨last, hlast⟩
  have hlast : last.val = is.length - 1 := by omega
  obtain ⟨i, hi⟩ : ∃ i, is[is.length - 1]? = some i := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨f, hf1, hf2⟩ := h.certs _ _ hi
  obtain ⟨f', hf3, hf4⟩ := hn
  rw [hf1] at hf3
  cases hf3
  have hic := h.last hcur hi
  obtain ⟨bits, hb1, hb2⟩ := (hg.node _ _ hic).issues
  rw [array_get (by rw [hlast]; exact hf1)]
  simp only [bind_ok]
  rw [hf2, array_get hb1]
  simp only [bind_ok]
  refine WP.spec_bind (Pₘ := fun x => match x.1 with
      | none => x.2 = c.frames ∧
          ∀ (j : Nat) (q : Parsed), next ≤ j → all[j]? = some q → wanted ps cur q = false
      | some j => next ≤ j.val ∧ (∃ q, all[j.val]? = some q ∧
          wanted ps cur q = true) ∧ (∀ (k : Nat) (q : Parsed), next ≤ k → k < j.val →
            all[k]? = some q → wanted ps cur q = false) ∧
          ∃ n : Std.Usize, n.val = j.val + 1 ∧ x.2 = c.frames.set last { f with next := n }) ?_ ?_
  · unfold path.Chain.next_issuer_loop
    apply loop.spec_decr_nat (fun (j : Std.Usize) => g.len.val - j.val)
      (fun j => next ≤ j.val ∧ ∀ (k : Nat) (q : Parsed), next ≤ k → k < j.val →
        all[k]? = some q → wanted ps cur q = false)
    · rintro j ⟨hj1, hj2⟩
      unfold path.Chain.next_issuer_loop.body
      by_cases hjl : j.val < g.len.val
      · rw [ite_eq_left (by scalar_tac)]
        obtain ⟨q, hq⟩ : ∃ q, all[j.val]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨s, hs1, hs2, -⟩ := shr_bit bits j (by omega)
        obtain ⟨d, hd1, hd2⟩ := (hg.node _ _ hq).canonical
        have hqa : q ∈ all := List.mem_of_getElem? hq
        have hfl := first_lt hqa
        obtain ⟨t, ht1, -, ht2⟩ := shr_bit c.used d (by omega)
        rw [hs1]
        simp only [lift, bind_ok]
        have hw : wanted ps cur q = (bits.val.testBit j.val &&
            !(c.used.val.testBit d.val)) := by
          rw [hb2 _ _ hq, hd2, h.unused hqa, decide_eq_true (by omega : 1 ≤ j.val), Bool.true_and]
          rfl
        have go : wanted ps cur q = false → ∀ j1 : Std.Usize, j1.val = j.val + 1 →
            next ≤ j1.val ∧ ∀ (k : Nat) (q : Parsed), next ≤ k → k < j1.val →
              all[k]? = some q → wanted ps cur q = false := by
          intro hwf j1 hj
          refine ⟨by omega, fun k r hk1 hk2 hr => ?_⟩
          by_cases hkj : k = j.val
          · subst hkj; rw [hq] at hr; cases hr; exact hwf
          · exact hj2 k r hk1 (by omega) hr
        by_cases hbit : bits.val.testBit j.val = true
        · rw [ite_eq_left (hs2.mpr hbit), array_get hd1]
          simp only [bind_ok]
          rw [ht1]
          simp only [bind_ok]
          by_cases hus : c.used.val.testBit d.val = false
          · rw [ite_eq_left (ht2.mpr hus)]
            refine WP.spec_bind (usize_succ hjl) ?_
            intro n hn
            rw [array_mut (by rw [hlast]; exact hf1)]
            simp only [bind_ok]
            change (ok (ControlFlow.done (some j, c.frames.set last { f with next := n })) :
              Result (ControlFlow Std.Usize ((Option Std.Usize) × (Array path.Frame 7#usize)))) ⦃ _ ⦄
            simp only [WP.spec_ok]
            exact ⟨hj1, ⟨q, hq, by rw [hw, hbit, hus]; rfl⟩, hj2, n, hn, rfl⟩
          · rw [ite_eq_right (fun e => hus (ht2.mp e))]
            refine WP.spec_bind (usize_succ hjl) ?_
            intro j1 hj
            simp only [WP.spec_ok]
            exact ⟨go (by rw [hw]; simp at hus; simp [hus]) j1 hj, by omega⟩
        · rw [ite_eq_right (fun e => hbit (hs2.mp e))]
          refine WP.spec_bind (usize_succ hjl) ?_
          intro j1 hj
          simp only [WP.spec_ok]
          exact ⟨go (by rw [hw]; simp at hbit; simp [hbit]) j1 hj, by omega⟩
      · rw [ite_eq_right (by scalar_tac)]
        simp only [WP.spec_ok, true_and]
        intro k q hk hq
        exact hj2 k q hk (by have := (List.getElem?_eq_some_iff.mp hq).1; omega) hq
    · exact ⟨by omega, fun k q h2 h3 => by omega⟩
  · rintro ⟨o, a⟩ hx
    cases o with
    | none =>
      simp only at hx
      obtain ⟨rfl, hx⟩ := hx
      change (ok ((none : Option Std.Usize), c) : Result _) ⦃ _ ⦄
      simp only [WP.spec_ok, true_and]
      exact Or.inr hx
    | some j =>
      simp only at hx
      obtain ⟨hx1, hx2, hx3, n, hx4, rfl⟩ := hx
      change (ok (some j, { c with frames := c.frames.set last { f with next := n } }) :
        Result (Option Std.Usize × path.Chain)) ⦃ _ ⦄
      simp only [WP.spec_ok]
      have hl7 : last.val < (7#usize : Std.Usize).val := by simp; omega
      refine ⟨hlt, hx1, hx2, hx3, ⟨hlen, hsmall, h.rel, ?_, h.used, h.distinct, h.head⟩,
        ⟨_, by rw [set_get _ _ _ _ hl7, ite_eq_left hlast.symm], hx4⟩, ?_⟩
      · intro k i' hk
        rw [set_get _ _ _ _ hl7]
        by_cases hkl : k = last.val
        · rw [ite_eq_left hkl]
          rw [hkl, hlast, hi] at hk
          cases hk
          exact ⟨_, rfl, hf2⟩
        · rw [ite_eq_right hkl]; exact h.certs k i' hk
      · intro k hk
        rw [set_get _ _ _ _ hl7, ite_eq_right (by omega)]

/-- **`Chain::path`** is the chain in reverse. -/
theorem chain_path_spec {all : List Parsed} {c : path.Chain} {is : List Std.Usize} {ps : List Parsed}
    (h : ChainOk all c is ps) :
    path.Chain.path c ⦃ order => order.val.take c.len.val = is.reverse ⦄ := by
  have hlen := h.len
  have hsmall := h.small
  unfold path.Chain.path path.Chain.path_loop
  refine WP.spec_mono (P₀ := fun (order : Std.Array Std.Usize 7#usize) =>
    ∀ k < is.length, order.val[is.length - 1 - k]? = is[k]?) ?_ ?_
  apply loop.spec_decr_nat
    (fun (s : Std.Array Std.Usize 7#usize × Std.Usize) => c.len.val - s.2.val)
    (fun s => s.2.val ≤ c.len.val ∧
      ∀ k < s.2.val, s.1.val[is.length - 1 - k]? = is[k]?)
  · rintro ⟨a, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold path.Chain.path_loop.body
    by_cases hlt : i.val < c.len.val
    · rw [ite_eq_left (by scalar_tac)]
      obtain ⟨j, hj⟩ : ∃ j, is[i.val]? = some j := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨f, hf1, hf2⟩ := h.certs _ _ hj
      rw [array_get hf1]
      simp only [bind_ok]
      step as ⟨n1, hn1⟩
      step as ⟨n2, hn2⟩
      have hn2 : n2.val = is.length - 1 - i.val := by omega
      have hl7 : n2.val < (7#usize : Std.Usize).val := by simp; omega
      rw [array_set _ _ _ hl7]
      simp only [bind_ok]
      refine WP.spec_bind (usize_succ hlt) ?_
      intro i1 hi1
      simp only [WP.spec_ok]
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [set_get _ _ _ _ hl7]
      by_cases hki : k = i.val
      · subst hki; rw [ite_eq_left hn2.symm, hj, hf2]
      · rw [ite_eq_right (by omega)]; exact hinv k (by omega)
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      intro k hk
      exact hinv k (by omega)
  · exact ⟨by simp, fun k hk => by simp at hk⟩
  · intro order ho
    have hol : order.val.length = 7 := by simpa using order.property
    apply List.ext_getElem?
    intro k
    rw [hlen]
    by_cases hk : k < is.length
    · rw [List.getElem?_take_of_lt hk, List.getElem?_reverse hk]
      have := ho (is.length - 1 - k) (by omega)
      rw [show is.length - 1 - (is.length - 1 - k) = k by omega] at this
      exact this
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end X509Verify
