import X509Verify.Proofs.PathServer

/-!
# The certificates presented and which issues which

`Graph.of` compares every name and encoding once, so the search reads bits. These theorems say
what each bit is.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## Arrays -/

theorem array_set {α : Type} {n : Std.Usize} (a : Std.Array α n) (i : Std.Usize) (x : α)
    (h : i.val < n.val) : Array.update a i x = ok (a.set i x) := by
  have := a.property
  unfold Array.update
  change (match a.val[i.val]? with | none => fail .arrayOutOfBounds | some _ => ok (a.set i x)) = _
  rw [List.getElem?_eq_getElem (by omega)]

theorem array_get {α : Type} {n : Std.Usize} {a : Std.Array α n} {i : Std.Usize} {x : α}
    (h : a.val[i.val]? = some x) : Array.index_usize a i = ok x := by
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail .arrayOutOfBounds | some x => ok x) = ok x
  rw [h]

theorem array_mut {α : Type} {n : Std.Usize} {a : Std.Array α n} {i : Std.Usize} {x : α}
    (h : a.val[i.val]? = some x) : Array.index_mut_usize a i = ok (x, a.set i) := by
  unfold Array.index_mut_usize
  rw [array_get h]
  simp only [bind_tc_ok]

theorem array_some {α : Type} {n : Std.Usize} (a : Std.Array α n) {i : Nat} (h : i < n.val) :
    ∃ x, a.val[i]? = some x := by
  have := a.property
  exact ⟨a.val[i], List.getElem?_eq_getElem (by omega)⟩

theorem set_get {α : Type} {n : Std.Usize} (a : Std.Array α n) (i : Std.Usize) (x : α) (j : Nat)
    (h : i.val < n.val) :
    (a.set i x).val[j]? = if j = i.val then some x else a.val[j]? := by
  have := a.property
  rw [Array.set_val_eq, List.getElem?_set]
  by_cases hj : j = i.val
  · subst hj; simp; omega
  · rw [ite_eq_right hj, ite_eq_right (fun e => hj e.symm)]

/-! ## Bits -/

theorem shl_one (j : Std.Usize) (h : j.val < 32) :
    ((1#u32 : Std.U32) <<< j) ⦃ b => ∀ k, b.val.testBit k = decide (k = j.val) ⦄ := by
  have hb : ((1#u32 : Std.U32) <<< j) ⦃ b => b.val = 1 <<< j.val % U32.size ⦄ := by
    step as ⟨b, hb⟩
    exact hb
  refine WP.spec_mono hb fun b hb k => ?_
  have : b.val = 2 ^ j.val := by
    rw [hb, Nat.shiftLeft_eq]
    have : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) h
    simp only [U32.size, U32.numBits]
    rw [Nat.mod_eq_of_lt (by simpa using this)]
    simp
  rw [this, Nat.testBit_two_pow]
  exact decide_eq_decide.mpr eq_comm

theorem shr_bit (b : Std.U32) (j : Std.Usize) (h : j.val < 32) :
    ∃ s, (b >>> j) = ok s ∧ (s &&& 1#u32 = 1#u32 ↔ b.val.testBit j.val = true) ∧
      (s &&& 1#u32 = 0#u32 ↔ b.val.testBit j.val = false) := by
  have hs : (b >>> j) ⦃ s => s.val = b.val >>> j.val ⦄ := by
    step as ⟨s, hs⟩
    exact hs
  obtain ⟨s, h1, h2⟩ := spec_returns hs
  refine ⟨s, h1, ?_⟩
  have h3 : (s &&& 1#u32).val = (b.val.testBit j.val).toNat := by
    rw [UScalar.val_and, h2]
    rw [show (1#u32 : Std.U32).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (b.val / 2 ^ j.val) with e | e <;> simp [e]
  constructor <;> rw [UScalar.eq_equiv, h3] <;> cases b.val.testBit j.val <;> simp

/-! ## The certificates -/

theorem max_certs : path.MAX_CERTS = ok 17#usize := by
  unfold path.MAX_CERTS
  simp only [path.MAX_PRESENTED_INTERMEDIATES]
  have h : ((1#usize : Std.Usize) + 16#usize) ⦃ z => z.val = 17 ⦄ := by
    step as ⟨z, hz⟩
    simpa using hz
  obtain ⟨z, h1, h2⟩ := spec_returns h
  rw [h1, show z = 17#usize from UScalar.eq_of_val_eq h2]

/-- The certificates read so far, and the specification's. -/
def CertsRel {N : Std.Usize} (c : path.Certs N) (ps : List Parsed) : Prop :=
  c.len.val = ps.length ∧ ps.length ≤ N.val ∧
    ∀ (i : Nat) (p : Parsed), ps[i]? = some p → ∃ a, c.list.val[i]? = some a ∧ PRel a p

/-- The intermediates that decode. -/
def decodable (bs : List Bytes) : List Parsed :=
  bs.filterMap fun b =>
    match X509.Spec.Certificate.decode b >>= Parsed.decode with
    | .ok p => some p
    | .error _ => none

def octetsOf (s : Slice (Slice Std.U8)) : List Bytes := s.val.map fun b => bytes b.val

/-- A list of capacity `N` holds the end entity and the intermediates that decode, or refuses
the chain with the path budget once more than `N - 1` of them decode. -/
theorem certs_spec {N : Std.Usize} (hN : 1 ≤ N.val) (inters : Slice (Slice Std.U8))
    (ee : path.Parsed) {ee' : Parsed} (he : PRel ee ee') :
    scan.each (path.Intermediates.Insts.X509_verifyScanStepCerts N) inters 0#usize
      (Slice.len inters) { list := Array.repeat N ee, len := 1#usize } ⦃ x =>
      match x.1 with
      | .Ok _ => CertsRel x.2 (ee' :: decodable (octetsOf inters))
      | .Err e => e = .PathBudget ∧ N.val - 1 < (decodable (octetsOf inters)).length ⦄ := by
  have hlen : (Slice.len inters).val = inters.val.length := by simp [Slice.length]
  refine WP.spec_mono (each_spec _ inters 0#usize (Slice.len inters) _ (by simp)
    (fun i s => CertsRel s (ee' :: decodable ((octetsOf inters).take i)))
    (fun e _ => e = .PathBudget ∧ N.val - 1 < (decodable (octetsOf inters)).length) ?_ ?_) ?_
  · refine ⟨by simp [decodable], by simpa [decodable] using hN, ?_⟩
    intro i p hp
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      exact ⟨ee, by simp only [Array.repeat_val, List.getElem?_replicate]; simp; omega, he⟩
    | succ i => simp [decodable] at hp
  · rintro i s - hi ⟨h1, h2, h3⟩
    rw [hlen] at hi
    obtain ⟨b, hb⟩ : ∃ b, inters.val[i.val]? = some b := ⟨_, List.getElem?_eq_getElem hi⟩
    have ht : (octetsOf inters).take (i.val + 1) =
        (octetsOf inters).take i.val ++ [bytes b.val] := by
      rw [List.take_succ]
      simp [octetsOf, hb]
    have hd : decodable ((octetsOf inters).take (i.val + 1)) =
        decodable ((octetsOf inters).take i.val) ++ decodable [bytes b.val] := by
      rw [ht]; exact List.filterMap_append
    change path.Intermediates.Insts.X509_verifyScanStepCerts.at (N := N) inters i s ⦃ _ ⦄
    unfold path.Intermediates.Insts.X509_verifyScanStepCerts.at
    rw [show Slice.index_usize inters i = ok b from index_some hb, bind_ok]
    refine WP.spec_bind (parsed_decode_spec b) ?_
    intro x hx
    rcases match_cases hx with ⟨p, p', rfl, hs, hr⟩ | ⟨e, rfl, hs⟩
    · have hone : decodable [bytes b.val] = [p'] := by simp [decodable, hs]
      simp only
      by_cases hf : s.len = N
      · rw [ite_eq_left hf]
        simp only [WP.spec_ok, true_and]
        have h4 : (decodable ((octetsOf inters).take i.val)).length = N.val - 1 := by
          have : s.len.val = N.val := by rw [hf]
          simp only [List.length_cons] at h1; omega
        have h5 : decodable (octetsOf inters) = decodable ((octetsOf inters).take (i.val + 1)) ++
            decodable ((octetsOf inters).drop (i.val + 1)) := by
          unfold decodable
          rw [← List.filterMap_append, List.take_append_drop]
        rw [h5, hd, hone]
        simp only [List.length_append, List.length_cons, List.length_nil, h4]
        omega
      · rw [ite_eq_right hf]
        have hlt : s.len.val < N.val := by
          have : s.len.val ≠ N.val := fun e => hf (UScalar.eq_of_val_eq e)
          omega
        rw [array_set _ _ _ (by simpa using hlt), bind_ok]
        refine WP.spec_bind (usize_succ (n := N) hlt) ?_
        intro n hn
        simp only [WP.spec_ok]
        rw [hd, hone]
        refine ⟨by simp only [List.length_cons, List.length_append, List.length_nil] at h1 ⊢; omega,
          by simp only [List.length_cons, List.length_append, List.length_nil] at h1 ⊢; omega, ?_⟩
        intro j q hq
        rw [← List.cons_append, List.getElem?_append] at hq
        rw [set_get _ _ _ _ (by simpa using hlt)]
        split at hq
        · rename_i hj
          rw [ite_eq_right (by omega)]
          exact h3 j q hq
        · rename_i hj
          have hj0 : j = s.len.val := by
            by_contra hne
            simp only [List.length_cons] at hj h1
            rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)] at hq
            cases hq
          rw [ite_eq_left hj0]
          rw [hj0, h1, Nat.sub_self] at hq
          cases hq
          exact ⟨p, rfl, hr⟩
    · have hnone : decodable [bytes b.val] = [] := by simp [decodable, hs]
      simp only [WP.spec_ok]
      rw [hd, hnone, List.append_nil]
      exact ⟨h1, h2, h3⟩
  · rintro ⟨x, s⟩ hx
    cases x with
    | Ok _ =>
      simp only at hx ⊢
      rwa [hlen, show inters.val.length = (octetsOf inters).length by simp [octetsOf],
        List.take_length] at hx
    | Err e => exact hx

/-! ## The graph -/

/-- The certificates of the graph and the specification's, the end entity first. -/
def AllRel (certs : Slice path.Parsed) (all : List Parsed) : Prop :=
  certs.val.length = all.length ∧ ∀ (i : Nat) (p : Parsed), all[i]? = some p →
    ∃ a, certs.val[i]? = some a ∧ PRel a p

/-- Whether `p`'s subject is `q`'s issuer. -/
def issuedBy (p q : Parsed) : Bool := p.cert.tbs.subject.matchesUpTo (some 16) q.cert.tbs.issuer

/-- Whether `a`'s subject is `q`'s issuer. -/
def anchoredBy (a : TrustAnchor) (q : Parsed) : Bool :=
  a.subject.matchesUpTo (some 16) q.cert.tbs.issuer

/-- The lowest index of a certificate with `p`'s encoding. -/
def firstOf (all : List Parsed) (p : Parsed) : Nat :=
  all.findIdx fun q => q.cert.encoding == p.cert.encoding

/-- What the graph says of certificate `c`. -/
structure NodeOk (g : path.Graph) (all : List Parsed) (anchors : List TrustAnchor) (c : Nat)
    (p : Parsed) : Prop where
  issues : ∃ b, g.issues.val[c]? = some b ∧ ∀ (j : Nat) (q : Parsed), all[j]? = some q →
    b.val.testBit j = (decide (1 ≤ j) && issuedBy q p)
  canonical : ∃ d, g.canonical.val[c]? = some d ∧ d.val = firstOf all p
  anchored : g.anchored.val[c]? = some (anchors.any (anchoredBy · p))

structure GraphOk (g : path.Graph) (all : List Parsed) (anchors : List TrustAnchor) : Prop where
  len : g.len.val = all.length
  small : all.length ≤ 17
  node : ∀ (c : Nat) (p : Parsed), all[c]? = some p → NodeOk g all anchors c p

theorem anchored_by_spec (anchors : Slice path.TrustAnchor) {anchors' : List TrustAnchor}
    (ha : List.Forall₂ AnchorRel anchors.val anchors') (a : path.Parsed) {p : Parsed}
    (hp : PRel a p) :
    scan.position path.Anchors.Insts.X509_verifyScanTest
      { anchors := anchors, issuer := a.cert.tbs.issuer } (Slice.len anchors) ⦃ o =>
      core.option.Option.is_some o = anchors'.any (anchoredBy · p) ⦄ := by
  have hl : (Slice.len anchors).val = anchors'.length := by
    rw [← ha.length_eq]; simp [Slice.length]
  refine WP.spec_mono (position_spec _ _ _
    (fun i => (anchors'[i]?.map (anchoredBy · p)).getD false) ?_) ?_
  · intro i hi
    change path.Anchors.Insts.X509_verifyScanTest.at _ i ⦃ _ ⦄
    unfold path.Anchors.Insts.X509_verifyScanTest.at
    rw [hl] at hi
    have hi2 : i.val < anchors.val.length := by rw [ha.length_eq]; exact hi
    have hr := (List.forall₂_iff_get.mp ha).2 i.val hi2 hi
    simp only [List.get_eq_getElem] at hr
    rw [show Slice.index_usize anchors i = ok anchors.val[i.val] from
      index_some (List.getElem?_eq_getElem hi2), List.getElem?_eq_getElem hi]
    simp only [bind_ok, Option.map_some, Option.getD_some]
    refine WP.spec_mono (name_matches_spec _ _ hr.nameOk hp.ok.tbs.issuer) ?_
    rintro _ rfl
    unfold anchoredBy
    rw [hr.subject, hp.cert]
    rfl
  · intro o ho
    cases o with
    | none =>
      simp only at ho
      rw [show core.option.Option.is_some (none : Option Std.Usize) = false from rfl]
      symm
      rw [List.any_eq_false]
      intro a' hm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      have := ho i (by omega)
      rw [List.getElem?_eq_getElem hi] at this
      simpa using this
    | some k =>
      simp only at ho
      obtain ⟨h1, h2, -⟩ := ho
      rw [hl] at h1
      rw [List.getElem?_eq_getElem h1] at h2
      rw [show core.option.Option.is_some (some k) = true from rfl]
      symm
      rw [List.any_eq_true]
      exact ⟨_, List.getElem_mem h1, h2⟩

theorem issues_spec (certs : Slice path.Parsed) {all : List Parsed} (hc : AllRel certs all)
    (hsmall : all.length ≤ 17) (h1 : 1 ≤ all.length) (a : path.Parsed) {p : Parsed}
    (hp : PRel a p) :
    scan.each path.Issues.Insts.X509_verifyScanStepU32
      { certs := certs, issuer := a.cert.tbs.issuer } 1#usize (Slice.len certs) 0#u32 ⦃ x =>
      x.1 = .Ok () ∧ ∀ (j : Nat) (q : Parsed), all[j]? = some q →
        x.2.val.testBit j = (decide (1 ≤ j) && issuedBy q p) ⦄ := by
  have hl : (Slice.len certs).val = all.length := by rw [← hc.1]; simp [Slice.length]
  refine WP.spec_mono (each_spec _ _ 1#usize _ _ (by simpa [hl] using h1)
    (fun i (b : Std.U32) => ∀ (j : Nat) (q : Parsed), all[j]? = some q →
      b.val.testBit j = (decide (1 ≤ j ∧ j < i) && issuedBy q p)) (fun _ _ => False) ?_ ?_) ?_
  · intro j q _
    simp only [show (1#usize : Std.Usize).val = 1 from rfl]
    have h : 1 ≤ j → j = 0 → issuedBy q p = false := fun h1 h2 => by omega
    simpa using h
  · intro i b hi1 hi hinv
    rw [hl] at hi
    change path.Issues.Insts.X509_verifyScanStepU32.at _ i b ⦃ _ ⦄
    unfold path.Issues.Insts.X509_verifyScanStepU32.at
    obtain ⟨q', hq'⟩ : ∃ q', all[i.val]? = some q' := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨c, hc1, hc2⟩ := hc.2 _ _ hq'
    rw [show Slice.index_usize certs i = ok c from index_some hc1]
    simp only [bind_ok]
    refine WP.spec_bind (name_matches_spec _ _ hc2.ok.tbs.subject hp.ok.tbs.issuer) ?_
    intro m hm
    have hm : m = issuedBy q' p := by rw [hm]; unfold issuedBy; rw [hc2.cert, hp.cert]; rfl
    have hi1 : 1 ≤ i.val := by simpa using hi1
    cases m with
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      intro j q hq
      rw [hinv j q hq]
      by_cases hj : j = i.val
      · subst hj; rw [hq'] at hq; cases hq; rw [← hm]; simp
      · congr 1; exact decide_eq_decide.mpr (by omega)
    | true =>
      simp only [ite_true]
      refine WP.spec_bind (shl_one i (by omega)) ?_
      intro s hs
      simp only [lift, bind_ok, WP.spec_ok]
      intro j q hq
      rw [UScalar.val_or, Nat.testBit_or, hinv j q hq, hs]
      by_cases hj : j = i.val
      · subst hj; rw [hq'] at hq; cases hq; rw [← hm]; simp [hi1]
      · rw [decide_eq_false hj, Bool.or_false]
        congr 1; exact decide_eq_decide.mpr (by omega)
  · rintro ⟨x, b⟩ hx
    cases x with
    | Err e => exact hx.elim
    | Ok u =>
      refine ⟨rfl, fun j q hq => ?_⟩
      simp only at hx
      rw [hx j q hq, hl]
      have := (List.getElem?_eq_some_iff.mp hq).1
      congr 1; exact decide_eq_decide.mpr (by omega)

theorem first_spec (certs : Slice path.Parsed) {all : List Parsed} (hc : AllRel certs all)
    (c : Std.Usize) (a : path.Parsed) {p : Parsed} (hp : PRel a p) (hcp : all[c.val]? = some p) :
    scan.position path.Encoded.Insts.X509_verifyScanTest
      { certs := certs, encoding := a.cert.encoding } c ⦃ o =>
      (o.getD c).val = firstOf all p ⦄ := by
  have hcl := (List.getElem?_eq_some_iff.mp hcp).1
  have hce := (List.getElem?_eq_some_iff.mp hcp).2
  refine WP.spec_mono (position_spec _ _ _
    (fun i => (all[i]?.map fun q => q.cert.encoding == p.cert.encoding).getD false) ?_) ?_
  · intro i hi
    change path.Encoded.Insts.X509_verifyScanTest.at _ i ⦃ _ ⦄
    unfold path.Encoded.Insts.X509_verifyScanTest.at
    obtain ⟨q', hq'⟩ : ∃ q', all[i.val]? = some q' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨b, hb1, hb2⟩ := hc.2 _ _ hq'
    rw [show Slice.index_usize certs i = ok b from index_some hb1, hq']
    simp only [bind_ok, Option.map_some, Option.getD_some]
    rw [slice_eq_spec]
    simp only [WP.spec_ok]
    rw [hb2.cert, hp.cert, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    rfl
  · intro o ho
    unfold firstOf
    cases o with
    | none =>
      simp only [Option.getD_none] at ho ⊢
      symm
      rw [List.findIdx_eq hcl]
      refine ⟨by simp [hce], fun j hj => ?_⟩
      have := ho j hj
      rw [List.getElem?_eq_getElem (by omega)] at this
      simpa using this
    | some k =>
      simp only [Option.getD_some] at ho ⊢
      obtain ⟨h1, h2, h3⟩ := ho
      symm
      rw [List.findIdx_eq (by omega)]
      rw [List.getElem?_eq_getElem (by omega)] at h2
      refine ⟨by simpa using h2, fun j hj => ?_⟩
      have := h3 j hj
      rw [List.getElem?_eq_getElem (by omega)] at this
      simpa using this

theorem graph_spec (certs : Slice path.Parsed) {all : List Parsed} (hc : AllRel certs all)
    (hsmall : all.length ≤ 17) (h1 : 1 ≤ all.length) (anchors : Slice path.TrustAnchor)
    {anchors' : List TrustAnchor} (ha : List.Forall₂ AnchorRel anchors.val anchors') :
    path.Graph.of certs anchors ⦃ x => ∃ g, x = .Ok g ∧ GraphOk g all anchors' ⦄ := by
  have hl : (Slice.len certs).val = all.length := by rw [← hc.1]; simp [Slice.length]
  unfold path.Graph.of
  simp only [max_certs, bind_ok]
  rw [show massert (Slice.len certs ≤ 17#usize) = ok () by
    unfold massert; rw [ite_eq_left (by scalar_tac)]]
  simp only [bind_ok]
  refine WP.spec_bind (each_spec _ _ 0#usize (Slice.len certs) _ (by simp)
    (fun i (g : path.Graph) => g.len.val = all.length ∧
      ∀ (c : Nat) (p : Parsed), c < i → all[c]? = some p → NodeOk g all anchors' c p)
    (fun _ _ => False) ⟨hl, fun c p h => absurd h (by simp)⟩ ?_) ?_
  · rintro i g - hi ⟨hg, hn⟩
    rw [hl] at hi
    change path.Relate.Insts.X509_verifyScanStepGraph.at _ i g ⦃ _ ⦄
    unfold path.Relate.Insts.X509_verifyScanStepGraph.at
    obtain ⟨p, hp⟩ : ∃ p, all[i.val]? = some p := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨a, ha1, ha2⟩ := hc.2 _ _ hp
    rw [show Slice.index_usize certs i = ok a from index_some ha1]
    simp only [bind_ok]
    refine WP.spec_bind (anchored_by_spec anchors ha a ha2) ?_
    intro o ho
    have hi17 : i.val < (17#usize : Std.Usize).val := by simp; omega
    obtain ⟨x1, hx1⟩ := array_some g.anchored hi17
    obtain ⟨x2, hx2⟩ := array_some g.issues hi17
    rw [array_mut hx1]
    simp only [bind_ok]
    refine WP.spec_bind (issues_spec certs hc hsmall h1 a ha2) ?_
    rintro ⟨r, bits⟩ ⟨hr, hbits⟩
    simp only at hr hbits
    subst hr
    accepted
    rw [array_mut hx2]
    simp only [bind_ok]
    refine WP.spec_bind (first_spec certs hc i a ha2 hp) ?_
    intro d hd
    have key : ∀ d : Std.Usize, d.val = firstOf all p →
        (let g' : path.Graph := { g with
            issues := g.issues.set i bits, canonical := g.canonical.set i d,
            anchored := g.anchored.set i (core.option.Option.is_some o) }
         g'.len.val = all.length ∧
          ∀ (c : Nat) (p : Parsed), c < i.val + 1 → all[c]? = some p →
            NodeOk g' all anchors' c p) := by
      intro d hd
      refine ⟨hg, fun c q hcl hq => ?_⟩
      by_cases he : c = i.val
      · subst he
        rw [hp] at hq; cases hq
        exact ⟨⟨bits, by simp only [set_get _ _ _ _ hi17, ite_true], hbits⟩,
          ⟨d, by simp only [set_get _ _ _ _ hi17, ite_true], hd⟩,
          by simp only [set_get _ _ _ _ hi17, ite_true, ho]⟩
      · obtain ⟨h1, h2, h3⟩ := hn c q (by omega) hq
        exact ⟨by simpa only [set_get _ _ _ _ hi17, ite_eq_right he] using h1,
          by simpa only [set_get _ _ _ _ hi17, ite_eq_right he] using h2,
          by simpa only [set_get _ _ _ _ hi17, ite_eq_right he] using h3⟩
    cases d with
    | none =>
      simp only [array_set _ _ _ hi17, bind_ok, WP.spec_ok]
      exact key i hd
    | some d =>
      simp only [array_set _ _ _ hi17, bind_ok, WP.spec_ok]
      exact key d hd
  · rintro ⟨x, g⟩ hx
    cases x with
    | Err e => exact hx.elim
    | Ok u =>
      accepted
      simp only [WP.spec_ok]
      simp only [hl] at hx
      exact ⟨g, rfl, hx.1, hsmall, fun c p hp =>
        hx.2 c p (List.getElem?_eq_some_iff.mp hp).1 hp⟩

end X509Verify
