/-
`Inner::parse` (`src/onion/inner.rs`) against rend-spec-v3 section 2.5.2.2: a second layer it
accepts has at least one introduction point, and each one's `auth-key` and `enc-key-cert`
(`CertBy`) are certificates of their types whose subjects are its authentication key and its
`enc-key`'s Edwards form, all naming the one descriptor signing key `signing_key`; `expires_s` is
at most every certificate's expiry. Only `Collected::intro_point` and `signer` change what the
parser collects, so the statement is an invariant of the parser's loop.
-/
import AnonRpcTor.Proofs.OnionInner
import AnonRpcTor.Proofs.OnionParse

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.OnionInnerParse

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionInner AnonRpcTor.Proofs AnonRpcTor.Proofs.Cert
open AnonRpcTor.Proofs.OnionCertified (bind_ok_inv of_spec)
open AnonRpcTor.Proofs.OnionInner

set_option linter.unusedSimpArgs false

theorem bind_eq_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    (x >>= f) = ok y ↔ ∃ a, x = ok a ∧ f a = ok y :=
  ⟨bind_ok_inv, fun ⟨a, h1, h2⟩ => by subst h1; simpa using h2⟩

theorem bind_eq_ok_iff' {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind x f = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := bind_eq_ok_iff

/-- One step of reading a conditional `= ok` hypothesis `h` apart. -/
syntax "okpeel" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| okpeel) => `(tactic| first
    | (simp only [bind_tc_eq, bind_eq_ok_iff', ok.injEq, Prod.mk.injEq, Std.uncurry_apply_pair] at h)
    | (obtain ⟨(⟨_, _⟩ : _ × _), _, h⟩ := h)
    | (obtain ⟨_, _, h⟩ := h)
    | (split at h))

/-- What `signer` does when it accepts: the signing key is the certificate's signer, which agrees
with any key seen before, and the expiry is the minimum so far. -/
theorem signer_ok (self : onion.inner.Collected) (cert : onion.inner.Certified)
    (c : onion.inner.Collected) (h : onion.inner.Collected.signer self cert = ok (.Ok (), c)) :
    c.signing_key = some cert.signer ∧ (∀ k, self.signing_key = some k → k = cert.signer) ∧
      (∃ x, c.expires_s = some x ∧ x.val ≤ cert.expires_s.val ∧
        ∀ s, self.expires_s = some s → x.val ≤ s.val) ∧
      c.intro_points = self.intro_points ∧ c.certs = self.certs := by
  unfold onion.inner.Collected.signer at h
  obtain ⟨x, hx, h⟩ := bind_ok_inv h
  have hxv : x.val ≤ cert.expires_s.val ∧ ∀ s, self.expires_s = some s → x.val ≤ s.val := by
    unfold core.option.Option.map_or at hx
    cases he : self.expires_s with
    | none => rw [he] at hx; simp at hx; subst hx; simp
    | some s =>
      rw [he] at hx
      simp only [onion.inner.Collected.signer.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64,
        onion.inner.Collected.signer.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once,
        ok.injEq] at hx
      subst hx
      simp only [core.cmp.impls.OrdU64.min, Option.some.injEq, forall_eq']
      split <;> scalar_tac
  cases hk : self.signing_key with
  | none =>
    rw [hk] at h
    simp only at h
    obtain ⟨r, _, h⟩ := bind_ok_inv h
    obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨rfl, by simp, ⟨x, rfl, hxv⟩, rfl, rfl⟩
    · obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h
      rename_i res _
      cases res with
      | Ok v => cases v
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hr1
        subst hr1; cases h.1
  | some k =>
    rw [hk] at h
    simp only [OnionNetdoc.array_u8_eq, bind_ok] at h
    split at h
    · rename_i hkk
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      have : k = cert.signer := Std.Array.ext _ _ (by simpa using hkk)
      subst this
      exact ⟨rfl, by simp, ⟨x, rfl, hxv⟩, rfl, rfl⟩
    · simp at h


/-- What `certified` accepts, with its expiry: cert-spec's `EXPIRATION_DATE` in seconds. -/
theorem certified_exp (bytes : Slice Std.U8) (t : cert.CertType) (c : onion.inner.Certified)
    (h : onion.inner.certified bytes t = ok (.Ok c)) :
    ∃ e, Spec.Cert.parseEd (nats bytes.val) = .ok e ∧ c.expires_s.val = Spec.Cert.expiresS e := by
  unfold onion.inner.certified at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hp := (of_spec (ed_parse_spec bytes) hr).1
  cases r with
  | Err _ => simp at h
  | Ok ec =>
    simp only at h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    have ht := of_spec (of_type_spec ec t) hr1
    split_ifs at ht with hty
    · subst ht
      simp only at h
      cases hs : ec.signed_with with
      | none =>
        simp [hs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | some k =>
        simp only [hs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok] at h
        split_ifs at h with hk
        · simp at h
        · obtain ⟨r3, _, h⟩ := bind_ok_inv h
          obtain ⟨cf, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨i, hi, h⟩ := bind_ok_inv h
            simp only [ok.injEq, core.result.Result.Ok.injEq] at h
            subst h
            have := of_spec (expires_s_spec ec) hi
            exact ⟨_, hp.symm, by simp [Spec.Cert.expiresS, edView, this]⟩
          · rename_i res _
            cases res with
            | Ok v => cases v
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
    · subst ht; simp at h

/-! ## The invariant -/

/-- Section 2.5.2.2's two certificates of an introduction point, among `certs`, by `k`. -/
def IpOk (k : List Nat) (certs : List (alloc.vec.Vec Std.U8)) (ip : onion.inner.IntroPoint) : Prop :=
  (∃ b ∈ certs, CertBy k HS_IP_V_SIGNING (nats ip.auth_key.val) (nats b.val)) ∧
    ∃ y, edwardsY (nats ip.enc_key.val) = some y ∧
      ∃ b ∈ certs, CertBy k HS_IP_CC_SIGNING y (nats b.val)

/-- `x` is at most every certificate's expiry. -/
def ExpOk (x : Nat) (certs : List (alloc.vec.Vec Std.U8)) : Prop :=
  ∀ b ∈ certs, ∃ ce, Spec.Cert.parseEd (nats b.val) = .ok ce ∧ x ≤ Spec.Cert.expiresS ce

/-- What the parser has collected so far is certified. -/
def Good (c : onion.inner.Collected) : Prop :=
  match c.signing_key with
  | none => c.intro_points.val = [] ∧ c.certs.val = []
  | some k => (∀ ip ∈ c.intro_points.val, IpOk (nats k.val) c.certs.val ip) ∧
      ∃ x, c.expires_s = some x ∧ ExpOk x.val c.certs.val

theorem residual_ne {S : Type} (res : core.result.Result Never onion.rules.NetdocError) (s c : S) :
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame onion.rules.NetdocError) res >>= fun r => ok (r, s)) ≠
      ok (.Ok (), c) := by
  cases res with
  | Ok v => cases v
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]

theorem branch_ok {T : Type} {r : core.result.Result T onion.rules.NetdocError} {v : T}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at h; rw [h]

theorem certBy_of (bytes : Slice Std.U8) (t : cert.CertType) (c : onion.inner.Certified)
    (h : onion.inner.certified bytes t = ok (.Ok c)) :
    CertBy (nats c.signer.val) (typeNum t) (nats c.subject.val) (nats bytes.val) := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := OnionCertified.certified_ok bytes t c h
  exact ⟨e, h1, h2, h3, h4, h5⟩

theorem opt_ne_false (o : Option (Array Std.U8 32#usize)) (y : Array Std.U8 32#usize) (b : Bool)
    (h : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      (Array.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8)) o (some y) = ok b)
    (hb : b = false) : o = some y := by
  subst hb
  cases o with
  | none =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
  | some x =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, Array.Insts.CoreCmpPartialEqArray,
      OnionNetdoc.array_u8_eq] at h
    rw [Std.Array.ext _ _ h]

theorem push_ok {T : Type} {v w : alloc.vec.Vec T} {x : T} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [ok.injEq] at h; subst h; simp
  · simp at h

theorem ipOk_mono {k : List Nat} {a b : List (alloc.vec.Vec Std.U8)} {ip : onion.inner.IntroPoint}
    (hab : ∀ x ∈ a, x ∈ b) (h : IpOk k a ip) : IpOk k b ip := by
  obtain ⟨⟨b1, hb1, h1⟩, y, hy, b2, hb2, h2⟩ := h
  exact ⟨⟨b1, hab _ hb1, h1⟩, y, hy, b2, hab _ hb2, h2⟩

theorem deref_nats (v : alloc.vec.Vec Std.U8) : nats (alloc.vec.Vec.deref v).val = nats v.val := by
  simp [alloc.vec.Vec.deref]

/-- `intro_point` keeps the invariant when it accepts. -/
theorem intro_point_good (self : onion.inner.Collected) (text : Str) (intro : onion.inner.Intro)
    (c : onion.inner.Collected) (hg : Good self)
    (h : onion.inner.Collected.intro_point self text intro = ok (.Ok (), c)) : Good c := by
  unfold onion.inner.Collected.intro_point at h
  -- required, link specifiers, onion key, auth-key, its object
  iterate 5
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    pick_goal 2
    · exact absurd h (residual_ne _ _ _)
  -- the auth-key cert
  obtain ⟨r5, hr5, h⟩ := bind_ok_inv h
  obtain ⟨cf5, hcf5, h⟩ := bind_ok_inv h
  split at h
  pick_goal 2
  · exact absurd h (residual_ne _ _ _)
  rename_i val5
  have hc5 := branch_ok hcf5; subst hc5
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  obtain ⟨p6, hs1, h⟩ := bind_ok_inv h
  obtain ⟨r6, self1⟩ := p6
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨cf6, hcf6, h⟩ := bind_ok_inv h
  split at h
  pick_goal 2
  · exact absurd h (residual_ne _ _ _)
  rename_i u6
  have hr6 := branch_ok hcf6; subst hr6
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  -- enc key, enc-key-cert, its object
  iterate 3
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    pick_goal 2
    · exact absurd h (residual_ne _ _ _)
  obtain ⟨r10, hr10, h⟩ := bind_ok_inv h
  obtain ⟨cf10, hcf10, h⟩ := bind_ok_inv h
  split at h
  pick_goal 2
  · exact absurd h (residual_ne _ _ _)
  rename_i val9
  have hc10 := branch_ok hcf10; subst hc10
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  split at h
  · simp at h
  rename_i hbf
  have hoy := opt_ne_false o val9.subject b hb (by simpa using hbf)
  obtain ⟨p11, hs2, h⟩ := bind_ok_inv h
  obtain ⟨r11, self2⟩ := p11
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨cf11, hcf11, h⟩ := bind_ok_inv h
  split at h
  pick_goal 2
  · exact absurd h (residual_ne _ _ _)
  rename_i u11
  have hr11 := branch_ok hcf11; subst hr11
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  have hA := certBy_of _ _ _ hr5
  obtain ⟨ea, hea, hxa⟩ := certified_exp _ _ _ hr5
  have hC := certBy_of _ _ _ hr10
  obtain ⟨ec, hec, hxc⟩ := certified_exp _ _ _ hr10
  have hE := of_spec (edwards_y_spec _) ho
  rw [hoy] at hE
  simp only [Option.map_some] at hE
  rw [deref_nats] at hA hC hea hec
  obtain ⟨k1, hk1, ⟨x1, hx1, hx1a, hx1s⟩, hip1, hc1⟩ := signer_ok _ _ _ hs1
  obtain ⟨k2, hk2, ⟨x2, hx2, hx2a, hx2s⟩, hip2, hc2⟩ := signer_ok _ _ _ hs2
  have hsame := hk2 _ k1
  rw [hsame] at hA
  obtain ⟨v, hv, h⟩ := bind_ok_inv h
  obtain ⟨v1, hv1, h⟩ := bind_ok_inv h
  have hvv := push_ok hv
  have hvv1 := push_ok hv1
  rw [hc2, hc1] at hvv
  rw [hvv] at hvv1
  have hcerts := hvv1
  have hx21 : x2.val ≤ x1.val := hx2s x1 hx1
  -- what both branches need
  have hold : ∀ ip ∈ self.intro_points.val,
      IpOk (nats val9.signer.val) v1.val ip := by
    intro ip hip
    unfold Good at hg
    cases hks : self.signing_key with
    | none => rw [hks] at hg; rw [hg.1] at hip; cases hip
    | some k0 =>
      rw [hks] at hg
      have := hk1 k0 hks
      rw [this, hsame] at hg
      exact ipOk_mono (fun x hx => by rw [hcerts]; simp [hx]) (hg.1 ip hip)
  have hexp : ExpOk x2.val v1.val := by
    intro bb hbb
    rw [hcerts] at hbb
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hbb
    rcases hbb with hbb | hbb | hbb
    · unfold Good at hg
      cases hks : self.signing_key with
      | none => rw [hks] at hg; rw [hg.2] at hbb; cases hbb
      | some k0 =>
        rw [hks] at hg
        obtain ⟨x0, hx0, hE0⟩ := hg.2
        obtain ⟨ce, hce, hle⟩ := hE0 bb hbb
        exact ⟨ce, hce, by have := hx1s x0 hx0; omega⟩
    · subst hbb; exact ⟨ea, hea, by omega⟩
    · subst hbb; exact ⟨ec, hec, by omega⟩
  have hnew : ∀ ip : onion.inner.IntroPoint, ip.auth_key = val5.subject →
      edwardsY (nats ip.enc_key.val) = some (nats val9.subject.val) →
      IpOk (nats val9.signer.val) v1.val ip := by
    intro ip h1 h2
    refine ⟨⟨_, ?_, h1 ▸ hA⟩, _, h2, _, ?_, hC⟩ <;> (rw [hcerts]; simp)
  split at h
  · obtain ⟨v2, hv2, h⟩ := bind_ok_inv h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have hvv2 := push_ok hv2
    unfold Good
    simp only [k2]
    refine ⟨fun ip hip => ?_, x2, hx2, hexp⟩
    rw [hvv2, hip2, hip1] at hip
    simp only [List.mem_append, List.mem_singleton] at hip
    rcases hip with hip | rfl
    · exact hold ip hip
    · exact hnew _ rfl hE.symm
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    unfold Good
    simp only [k2]
    refine ⟨fun ip hip => ?_, x2, hx2, hexp⟩
    rw [hip2, hip1] at hip
    exact hold ip hip


/-! ## The parser -/

theorem header_item_coll (self : onion.inner.Parser) (text : Str) (item : onion.rules.Item)
    (r : core.result.Result Unit onion.rules.NetdocError) (p : onion.inner.Parser)
    (h : onion.inner.Parser.header_item self text item = ok (r, p)) : p.collected = self.collected := by
  unfold onion.inner.Parser.header_item at h
  repeat' okpeel
  all_goals rfl

theorem close_good (self : onion.inner.Parser) (text : Str) (p : onion.inner.Parser)
    (hg : Good self.collected) (h : onion.inner.Parser.close self text = ok (.Ok (), p)) :
    Good p.collected := by
  unfold onion.inner.Parser.close at h
  rcases hi : self.intro with _ | intro <;> simp only [hi, core.option.Option.take] at h
  all_goals repeat' okpeel
  all_goals first
    | exact hg
    | (subst_vars; exact intro_point_good _ _ _ _ hg ‹_›)


theorem residual_eq {T : Type} (res : core.result.Result Never onion.rules.NetdocError)
    (r : core.result.Result T onion.rules.NetdocError)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame onion.rules.NetdocError) res = ok r) : ∃ e, r = .Err e := by
  cases res with
  | Ok v => cases v
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    exact ⟨e, h.symm⟩

theorem close_branch_good (self : onion.inner.Parser) (text : Str)
    (r : core.result.Result Unit onion.rules.NetdocError) (q : onion.inner.Parser) (a : Unit)
    (h : onion.inner.Parser.close self text = ok (r, q))
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue a))
    (hg : Good self.collected) : Good q.collected := by
  have := branch_ok hb; subst this
  exact close_good _ _ _ hg h

theorem item_good (self : onion.inner.Parser) (text : Str) (item : onion.rules.Item)
    (p : onion.inner.Parser) (hg : Good self.collected)
    (h : onion.inner.Parser.item self text item = ok (.Ok (), p)) : Good p.collected := by
  unfold onion.inner.Parser.item at h
  repeat' okpeel
  all_goals first
    | exact hg
    | (subst_vars; rw [header_item_coll _ _ _ _ _ ‹_›]; exact hg)
    | (dsimp only; exact close_branch_good _ _ _ _ _ (by assumption) (by assumption) hg)
    | (exfalso; obtain ⟨e, he⟩ := residual_eq _ _ (by assumption); simp_all)


/-- A second layer as section 2.5.2.2 has it: at least one introduction point, each with its two
certificates by the signing key, and an expiry no later than any certificate's. -/
def InnerOk (i : onion.inner.Inner) : Prop :=
  i.intro_points.val ≠ [] ∧
    (∀ ip ∈ i.intro_points.val, IpOk (nats i.signing_key.val) i.certs.val ip) ∧
    ExpOk i.expires_s.val i.certs.val

theorem finish_ok (self : onion.inner.Parser) (text : Str) (inner : onion.inner.Inner)
    (hg : Good self.collected) (h : onion.inner.Parser.finish self text = ok (.Ok inner)) :
    InnerOk inner := by
  unfold onion.inner.Parser.finish at h
  obtain ⟨⟨r, q⟩, hc, h⟩ := bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok u =>
    have hq := close_good _ _ _ hg (by cases u; exact hc)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    cases hck : q.checked with
    | none =>
      simp [hck, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | some hd =>
      simp only [hck, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok] at h
      cases hk : q.collected.signing_key with
      | none =>
        simp [hk, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | some k =>
        simp only [hk, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok] at h
        cases hx : q.collected.expires_s with
        | none =>
          simp [hx, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | some x =>
          simp only [hx, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            bind_ok, alloc.vec.Vec.is_empty] at h
          split at h
          · simp at h
          · rename_i hne
            simp only [ok.injEq, core.result.Result.Ok.injEq] at h
            subst h
            unfold Good at hq
            rw [hk] at hq
            obtain ⟨hip, x', hx', hexp⟩ := hq
            rw [hx] at hx'
            cases hx'
            refine ⟨fun e => hne ?_, hip, hexp⟩
            simp [alloc.vec.Vec.length, e]

theorem parse_loop_ok (text : Str) (ha : Netdoc.asciiBounded (nats (Lexer.sv text))) :
    ∀ (n : Nat) (items : onion.rules.Items) (parser : onion.inner.Parser),
      (Lexer.sv text).length - items.lexer.position.val = n → items.lexer.text = text →
      Lexer.Inv items.lexer → items.failed = false → Good parser.collected →
      ∀ inner, onion.inner.Inner.parse_loop text items parser = ok (.Ok inner) → InnerOk inner := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro items parser hn ht hI hf hg inner h
  unfold onion.inner.Inner.parse_loop at h
  unfold loop at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at hr
  unfold onion.inner.Inner.parse_loop.body at hr
  obtain ⟨⟨o, items1⟩, hn1, hr⟩ := bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  have hsp := of_spec (OnionNetdoc.next_item_spec items hI (by rw [ht]; exact ha) hf) hn1
  obtain ⟨ht1, hI1, hpos1, hcase⟩ := hsp
  simp only at ht1 hI1 hpos1 hcase
  split at hcase
  · rename_i hlt
    split at hcase
    · obtain ⟨rfl, _⟩ := hcase
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at hr
      subst hr
      simp at h
    · rename_i it q hit
      obtain ⟨it', rfl, hiv, hq, hf1⟩ := hcase
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr
      obtain ⟨⟨ri, p1⟩, hi, hr⟩ := bind_ok_inv hr
      simp only [Std.uncurry_apply_pair] at hr
      cases ri with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hr
        subst hr
        simp at h
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq] at hr
        subst hr
        simp only at h
        have hg1 := item_good _ _ _ _ hg (by cases u; exact hi)
        have hgt := OnionNetdoc.itemAt_gt _ _ _ _ hit
        rw [ht] at hlt
        exact ih _ (by omega) items1 p1 rfl (ht1.trans ht) hI1 hf1 hg1 inner
          (by unfold onion.inner.Inner.parse_loop; exact h)
  · obtain ⟨h1, h2⟩ := hcase
    rw [h1] at hr
    simp only at hr
    obtain ⟨rf, hf', hr⟩ := bind_ok_inv hr
    simp at hr
    subst hr
    simp at h
    subst h
    exact finish_ok _ _ _ hg hf'

/-- Section 2.5.2.2: a second layer `Inner::parse` accepts is `InnerOk`. The premise is the
lexer's, and every `str` meets it (`Lexer.asciiBounded_of_valid`). -/
theorem parse_ok (text : Str) (ha : Netdoc.asciiBounded (nats (Lexer.sv text)))
    (inner : onion.inner.Inner) (h : onion.inner.Inner.parse text = ok (.Ok inner)) :
    InnerOk inner := by
  unfold onion.inner.Inner.parse at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hs := of_spec (OnionNetdoc.items_new_spec text) hr
  split at hs
  · subst hs
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  · obtain ⟨it, rfl, hf, ht, hp, hI⟩ := hs
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨a, _, h⟩ := bind_ok_inv h
    obtain ⟨s0, _, h⟩ := bind_ok_inv h
    exact parse_loop_ok text ha _ it _ rfl ht hI hf (by simp [Good, alloc.vec.Vec.new]) inner h

end AnonRpcTor.Proofs.OnionInnerParse