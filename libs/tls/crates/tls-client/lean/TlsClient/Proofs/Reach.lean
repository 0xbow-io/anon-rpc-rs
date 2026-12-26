import X509Verify.Proofs.PathVerify

/-!
# The trust anchors a search can reach

`X509.Spec.verifyServer` tries a trust anchor only where its subject is a presented certificate's
issuer. An anchor that no certificate names as its issuer can go, then, without changing the
answer, which is what lets `Roots` decode only the roots a chain needs.
-/

open X509.Spec X509.Spec.Der X509Verify

namespace TlsClient.TrustP

theorem tryAll_filter (time : DateTime) (ref : ReferenceId) (cur : Parsed) (chain : List Parsed)
    (p : TrustAnchor → Bool) (h : ∀ a, anchoredBy a cur = true → p a = true)
    (l : List TrustAnchor) (st : Search) :
    tryAll time ref cur chain (l.filter p) st = tryAll time ref cur chain l st := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a with
    | true =>
      rw [List.filter_cons_of_pos hp]
      unfold tryAll
      split
      · split
        · rfl
        · split
          · rfl
          · exact ih _
      · exact ih st
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), ih]
      have ha : anchoredBy a cur = false := by
        cases hb : anchoredBy a cur with
        | false => rfl
        | true => rw [h a hb] at hp; exact absurd hp (by simp)
      conv => rhs; unfold tryAll
      rw [ha]; rfl

theorem descend_congr {rec rec' : List Parsed → Search → Except Search Unit} (cur : Parsed)
    (chain : List Parsed) (l : List Parsed)
    (h : ∀ i ∈ l, ∀ st, rec (chain ++ [i]) st = rec' (chain ++ [i]) st) (st : Search) :
    descend rec cur chain l st = descend rec' cur chain l st := by
  induction l generalizing st with
  | nil => rfl
  | cons i l ih =>
    have ih := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    unfold descend
    rw [h i List.mem_cons_self]
    split
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact ih _
    · exact ih st

/-- The search over the anchors `p` keeps is the search over all of them, when `p` keeps every
anchor that could have issued a certificate of `all`. -/
theorem search_filter (anchors : List TrustAnchor) (inters all : List Parsed) (time : DateTime)
    (ref : ReferenceId) (p : TrustAnchor → Bool)
    (h : ∀ q ∈ all, ∀ a, anchoredBy a q = true → p a = true) (hi : ∀ q ∈ inters, q ∈ all)
    (d : Nat) : ∀ (chain : List Parsed) (cur : Parsed), chain.getLast? = some cur → cur ∈ all →
      ∀ st, search bd (anchors.filter p) inters time ref d chain st =
        search bd anchors inters time ref d chain st := by
  induction d with
  | zero =>
    intro chain cur hc hm st
    rw [search_eq _ _ _ _ _ hc, search_eq _ _ _ _ _ hc, tryAll_filter _ _ _ _ _ (h cur hm)]
    rfl
  | succ d ih =>
    intro chain cur hc hm st
    rw [search_eq _ _ _ _ _ hc, search_eq _ _ _ _ _ hc, tryAll_filter _ _ _ _ _ (h cur hm)]
    have hd : ∀ st', below (anchors.filter p) inters time ref cur chain inters st' (d + 1) =
        below anchors inters time ref cur chain inters st' (d + 1) := fun st' =>
      descend_congr cur chain inters
        (fun i hm st => ih _ i (by simp) (hi i hm) st) st'
    simp only [hd]

theorem parsed_cert {c : Certificate} {q : Parsed} (h : Parsed.decode c = .ok q) : q.cert = c := by
  unfold Parsed.decode at h
  cases he : Extensions.decode c.tbs with
  | error e => rw [he] at h; exact absurd h (by simp [bind, Except.bind])
  | ok e =>
    rw [he] at h
    have h : (⟨c, e⟩ : Parsed) = q := by
      simpa [bind, Except.bind, pure, Except.pure] using h
    rw [← h]

theorem parsed_of {b : Bytes} {q : Parsed}
    (h : X509.Spec.Certificate.decode b >>= Parsed.decode = .ok q) :
    X509.Spec.Certificate.decode b = .ok q.cert := by
  cases hc : X509.Spec.Certificate.decode b with
  | error e => rw [hc] at h; exact absurd h (by simp [bind, Except.bind])
  | ok c => rw [hc] at h; rw [parsed_cert (c := c) h]

/-- **`verifyServer` doesn't see an anchor that no presented certificate names as its issuer.** -/
theorem verifyServer_filter (anchors : List TrustAnchor) (endEntity : Bytes)
    (intermediates : List Bytes) (time : DateTime) (ref : ReferenceId) (p : TrustAnchor → Bool)
    (h : ∀ b ∈ endEntity :: intermediates, ∀ c, X509.Spec.Certificate.decode b = .ok c →
      ∀ a : TrustAnchor, a.subject.matchesUpTo (some 16) c.tbs.issuer = true → p a = true) :
    verifyServer (anchors.filter p) endEntity intermediates time ref =
      verifyServer anchors endEntity intermediates time ref := by
  rw [verifyServer_eq, verifyServer_eq]
  cases hd : X509.Spec.Certificate.decode endEntity >>= Parsed.decode with
  | error e => simp only [cert_bind_err]
  | ok ee =>
    simp only [cert_bind_ok]
    rw [search_filter anchors (decodable intermediates) (ee :: decodable intermediates) time ref p
      ?_ (fun q hq => List.mem_cons_of_mem _ hq) 6 [ee] ee rfl List.mem_cons_self]
    intro q hq a ha
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h _ List.mem_cons_self _ (parsed_of hd) a ha
    · unfold decodable at hq
      obtain ⟨b, hb, hq⟩ := List.mem_filterMap.mp hq
      split at hq
      · rename_i q' hq'
        cases hq
        exact h b (List.mem_cons_of_mem _ hb) _ (parsed_of hq') a ha
      · cases hq

end TlsClient.TrustP
