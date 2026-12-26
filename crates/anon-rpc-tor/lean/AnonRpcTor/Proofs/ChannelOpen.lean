/-
The channel handshake of `channel.rs` (tor-spec "Negotiating and initializing channels",
`negotiating-channels.md`): each of the four steps a client takes after sending VERSIONS, and the
whole of what opening a channel requires.

- `on_versions` takes a VERSIONS cell and keeps the link protocol `Spec.Link.negotiate` gives.
- `on_certs` takes a CERTS cell only when `Spec.Link.certs` reads its body, and keeps the body.
- `on_challenge` takes an AUTH_CHALLENGE cell only when `Spec.Link.authChallenge` reads it.
- `on_netinfo` opens the channel only on a NETINFO cell `Spec.Link.netinfo` reads, and only when
  the kept CERTS body holds tor-spec's chain (`ChainSpec`): the identities it returns are the
  ones the chain certifies, they are the ones the caller asked for, and none of the three
  certificates had expired at the time it checked.
-/
import AnonRpcTor.Proofs.ChannelSpec
import AnonRpcTor.Proofs.LinkParse

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.ChannelOpen

open AnonRpcTor.Spec AnonRpcTor.Spec.Link AnonRpcTor.Proofs AnonRpcTor.Proofs.Channel
  AnonRpcTor.Proofs.LinkParse

set_option hygiene false in
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    | (split at h)
    | (dsimp only at h))))

theorem cmdByte_lt (c : cell.Command) : cmdByte c < 2 ^ 8 := by cases c <;> decide

theorem cmdByte_inj {a b : cell.Command} (h : cmdByte a = cmdByte b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [cmdByte] at h)

theorem expect_ok {raw : cell.RawCell} {c : cell.Command} {u : Unit}
    (h : channel.expect raw c = ok (.Ok u)) : raw.command = c := by
  obtain ⟨cid, cmd, body⟩ := raw
  unfold channel.expect cell.Command.Insts.CoreCmpPartialEqCommand.eq at h
  simp only [bind_ok] at h
  split at h
  · rename_i hb
    cases cmd <;> cases c <;> first | rfl | (simp [cell.Command.read_discriminant] at hb)
  · simp [lift] at h

/-! The expiry check -/

theorem timely_loop_spec (s : Slice Std.U64) (now : Std.U64) (it : core.ops.range.Range Std.Usize)
    (hend : it.end.val = s.length)
    (hpre : ∀ (j : Nat) (x : Std.U64), j < it.start.val → s.val[j]? = some x → now.val ≤ x.val) :
    channel.timely_loop it s now ⦃ o => o = none → ∀ (j : Nat) (x : Std.U64), s.val[j]? = some x → now.val ≤ x.val ⦄ := by
  unfold channel.timely_loop
  apply loop.spec_decr_nat (fun (r : core.ops.range.Range Std.Usize) => r.end.val - r.start.val)
    (fun r => r.end = it.end ∧ ∀ (j : Nat) (x : Std.U64), j < r.start.val → s.val[j]? = some x → now.val ≤ x.val)
  · rintro r ⟨he, hp⟩
    unfold channel.timely_loop.body
    by_cases hlt : r.start.val < r.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec r hlt as ⟨o, r1, ho, hs1, he1⟩
      subst ho
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.get, bind_ok]
      have hin : r.start.val < s.length := by rw [← hend, ← he]; exact hlt
      have hget : s[r.start]? = some (s.val[r.start.val]'(by simpa [Slice.length] using hin)) := by
        simp [Slice.length] at hin; simp [hin]
      rw [hget]
      simp only
      split
      · simp
      · rename_i hle
        simp only [WP.spec_ok]
        have he1v : r1.end.val = r.end.val := by rw [he1]
        refine ⟨he1.trans he, ?_, by omega⟩
        intro j x hj hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hs1 ▸ hj) with hj | hj
        · exact hp j x hj hx
        · subst hj
          simp [Slice.length] at hin
          rw [List.getElem?_eq_getElem hin] at hx
          cases hx
          scalar_tac
    · step with core.iter.range.IteratorRange.next_Usize_none_spec r (by omega) as ⟨o, r1, ho, hr⟩
      subst ho
      simp only [WP.spec_ok]
      intro _ j x hx
      have hj : j < s.length := by
        have := List.getElem?_eq_some_iff.mp hx
        simpa [Slice.length] using this.1
      exact hp j x (by rw [he, hend] at *; omega) hx
  · exact ⟨rfl, hpre⟩

/-- `timely` passes only when no expiry it is given lies before `now`. -/
theorem timely_ok {s : Slice Std.U64} {now : Std.U64} {skew : channel.Skew} {u : Unit}
    (h : channel.timely s now skew = ok (.Ok u)) :
    ∀ (j : Nat) (x : Std.U64), s.val[j]? = some x → now.val ≤ x.val := by
  unfold channel.timely at h
  have hl := timely_loop_spec s now { start := 0#usize, «end» := Slice.len s } (by simp)
    (by intro j x hj; simp at hj)
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  rw [ho, WP.spec_ok] at hl
  cases o with
  | none => exact hl rfl
  | some l =>
    exfalso
    simp only at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · simp at h
    · simp at h
    · split at h <;> simp at h

/-! The identity and expiry checks of `verify` -/

theorem ed_ok_spec {o : Option (Array Std.U8 32#usize)} {v : Array Std.U8 32#usize}
    (h : core.option.Option.is_none_or
      channel.verify.closure_2.Insts.CoreOpsFunctionFnOnceTupleArrayU832Bool o v = ok true) :
    ∀ id, o = some id → id = v := by
  intro id hid
  subst hid
  simp only [core.option.Option.is_none_or,
    channel.verify.closure_2.Insts.CoreOpsFunctionFnOnceTupleArrayU832Bool,
    channel.verify.closure_2.Insts.CoreOpsFunctionFnOnceTupleArrayU832Bool.call_once,
    Proofs.array_u8_eq, ok.injEq, decide_eq_true_eq] at h
  exact Std.Array.ext _ _ h

theorem rsa_ok_spec {o : Option (Array Std.U8 20#usize)} {v : Array Std.U8 20#usize}
    (h : core.option.Option.is_none_or
      channel.verify.closure_3.Insts.CoreOpsFunctionFnOnceTupleArrayU820Bool o v = ok true) :
    ∀ id, o = some id → id = v := by
  intro id hid
  subst hid
  simp only [core.option.Option.is_none_or,
    channel.verify.closure_3.Insts.CoreOpsFunctionFnOnceTupleArrayU820Bool,
    channel.verify.closure_3.Insts.CoreOpsFunctionFnOnceTupleArrayU820Bool.call_once,
    Proofs.array_u8_eq, ok.injEq, decide_eq_true_eq] at h
  exact Std.Array.ext _ _ h

theorem ed_expires {c : cert.EdCert} {x : Std.U64} (h : cert.EdCert.expires_s c = ok x) :
    x.val = c.expiration_hours.val * 3600 := by
  have hs : cert.EdCert.expires_s c ⦃ y => y.val = c.expiration_hours.val * 3600 ⦄ := by
    unfold cert.EdCert.expires_s
    simp only [lift, bind_ok]
    unfold cert.SECONDS_PER_HOUR
    step*
  rw [h, WP.spec_ok] at hs
  exact hs

theorem cross_expires {c : cert.RsaCrossCert} {x : Std.U64} (h : cert.RsaCrossCert.expires_s c = ok x) :
    x.val = c.expiration_hours.val * 3600 := by
  have hs : cert.RsaCrossCert.expires_s c ⦃ y => y.val = c.expiration_hours.val * 3600 ⦄ := by
    unfold cert.RsaCrossCert.expires_s
    simp only [lift, bind_ok]
    unfold cert.SECONDS_PER_HOUR
    step*
  rw [h, WP.spec_ok] at hs
  exact hs

theorem ed_bound {c : cert.EdCert} {x now : Std.U64} (h : cert.EdCert.expires_s c = ok x)
    (hn : now.val ≤ x.val) : now.val ≤ c.expiration_hours.val * 3600 := ed_expires h ▸ hn

theorem cross_bound {c : cert.RsaCrossCert} {x now : Std.U64}
    (h : cert.RsaCrossCert.expires_s c = ok x) (hn : now.val ≤ x.val) :
    now.val ≤ c.expiration_hours.val * 3600 := cross_expires h ▸ hn

theorem three_ok {a b c now : Std.U64}
    (h : ∀ (j : Nat) (x : Std.U64),
      (Array.to_slice (Array.make 3#usize [a, b, c] (by simp))).val[j]? = some x → now.val ≤ x.val) :
    now.val ≤ a.val ∧ now.val ≤ b.val ∧ now.val ≤ c.val :=
  ⟨h 0 a (by simp), h 1 b (by simp), h 2 c (by simp)⟩

/-- `verify` returns identities only when they are the ones `target` asks for, and only when none of
IDENTITY_V_SIGNING, the cross-certificate and SIGNING_V_TLS had expired at `now` (in seconds). -/
theorem verify_target (certs : link.Certs) (target : channel.Target)
    (tls : Array Std.U8 32#usize) (now : Std.U64) (skew : channel.Skew) (ids : channel.RelayIds)
    (h : channel.verify certs target tls now skew = ok (.Ok ids)) :
    (∀ id, target.ed_id = some id → id = ids.ed_id) ∧
    (∀ id, target.rsa_id = some id → id = ids.rsa_id) ∧
    ∃ (sb cb tb : Slice Std.U8) (sc tc : cert.EdCert) (xc : cert.RsaCrossCert),
      link.Certs.only certs channel.CERT_TYPE_IDENTITY_V_SIGNING = ok (.Ok sb) ∧
      cert.EdCert.parse sb = ok (.Ok sc) ∧
      link.Certs.only certs channel.CERT_TYPE_RSA_ID_V_IDENTITY = ok (.Ok cb) ∧
      cert.RsaCrossCert.parse cb = ok (.Ok xc) ∧
      link.Certs.only certs channel.CERT_TYPE_SIGNING_V_TLS = ok (.Ok tb) ∧
      cert.EdCert.parse tb = ok (.Ok tc) ∧
      now.val ≤ sc.expiration_hours.val * 3600 ∧ now.val ≤ xc.expiration_hours.val * 3600 ∧
      now.val ≤ tc.expiration_hours.val * 3600 := by
  unfold channel.verify at h
  crunch
  all_goals (try (exact absurd h (from_res_ne _ _ _)))
  all_goals (try (simp at h; done))
  all_goals (try (simp only [↓reduceIte] at h))
  all_goals crunch
  all_goals (try (simp at h; done))
  all_goals (try (simp only [ok.injEq, core.result.Result.Ok.injEq] at h))
  all_goals (try (simp only [Bool.not_eq_true, lift, ok.injEq] at *))
  all_goals subst_vars
  all_goals (try (simp only [branch_ok] at *))
  all_goals subst_vars
  all_goals (try (simp only [map_err_ok] at *))
  all_goals subst_vars
  all_goals (obtain ⟨rfl, -⟩ :=
    of_type_ok ‹cert.EdCert.of_type _ cert.CertType.IdentityVSigning = ok (.Ok _)›)
  all_goals (obtain ⟨rfl, -⟩ :=
    of_type_ok ‹cert.EdCert.of_type _ cert.CertType.SigningVTlsCert = ok (.Ok _)›)
  obtain ⟨t1, t2, t3⟩ := three_ok (timely_ok ‹channel.timely _ now skew = ok _›)
  refine ⟨ed_ok_spec (by assumption), rsa_ok_spec (by assumption), _, _, _, _, _, _,
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    ed_bound (by assumption) (by assumption), cross_bound (by assumption) (by assumption),
    ed_bound (by assumption) (by assumption)⟩

/-! The four steps -/

theorem spec_ok_eq {α : Type} {x : Result α} {v : α} {P : α → Prop} (h : x ⦃ P ⦄) (hv : x = ok v) :
    P v := by
  rw [hv, WP.spec_ok] at h; exact h

/-- `on_versions` moves on only from a VERSIONS cell, with the link protocol `Spec.Link.negotiate`
gives a client of `LINK_VERSIONS`. -/
theorem on_versions_ok (st : channel.AwaitVersions) (raw : cell.RawCell) (st' : channel.AwaitCerts)
    (h : channel.AwaitVersions.on_versions st raw = ok (.Ok st')) :
    raw.command = .Versions ∧ negotiate linkVersions (nats raw.body.val) = .ok st'.version.val ∧
    st'.target = st.target ∧ st'.sent = st.sent := by
  unfold channel.AwaitVersions.on_versions at h
  crunch
  all_goals (try (exact absurd h (from_res_ne _ _ _)))
  all_goals (try (simp at h; done))
  all_goals (simp only [ok.injEq, core.result.Result.Ok.injEq] at h)
  all_goals subst_vars
  all_goals (simp only [branch_ok] at *)
  all_goals subst_vars
  refine ⟨expect_ok (by assumption), ?_, by first | rfl | trivial, by first | rfl | trivial⟩
  have hn := spec_ok_eq (negotiate_spec raw.body) (by assumption)
  simp only [negView, Option.some.injEq] at hn
  exact hn.symm

theorem to_vec_val (s : Slice Std.U8) (v : alloc.vec.Vec Std.U8)
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v) : v.val = s.val := by
  unfold alloc.slice.Slice.to_vec at h
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  simp only [ok.injEq] at h
  subst h
  have := Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (by intros; rfl)
  rw [hc, WP.spec_ok] at this
  subst this
  rfl

/-- `on_certs` moves on only from a CERTS cell whose body `Spec.Link.certs` reads, and keeps that
body for `on_netinfo`. -/
theorem on_certs_ok (st : channel.AwaitCerts) (raw : cell.RawCell) (st' : channel.AwaitChallenge)
    (h : channel.AwaitCerts.on_certs st raw = ok (.Ok st')) :
    raw.command = .Certs ∧ (certs (nats raw.body.val)).isSome ∧ st'.certs.val = raw.body.val ∧
    st'.target = st.target ∧ st'.sent = st.sent ∧ st'.version = st.version := by
  unfold channel.AwaitCerts.on_certs at h
  crunch
  all_goals (try (exact absurd h (from_res_ne _ _ _)))
  all_goals (try (simp at h; done))
  all_goals (simp only [ok.injEq, core.result.Result.Ok.injEq] at h)
  all_goals subst_vars
  all_goals (simp only [branch_ok] at *)
  all_goals subst_vars
  refine ⟨expect_ok (by assumption), ?_, to_vec_val _ _ (by assumption), by first | rfl | trivial,
    by first | rfl | trivial, by first | rfl | trivial⟩
  have hc := spec_ok_eq (certs_parse_accepts raw.body) (by assumption)
  rw [← hc]; rfl

/-- `on_challenge` moves on only from an AUTH_CHALLENGE cell whose body `Spec.Link.authChallenge`
reads. -/
theorem on_challenge_ok (st : channel.AwaitChallenge) (raw : cell.RawCell)
    (st' : channel.AwaitNetinfo) (h : channel.AwaitChallenge.on_challenge st raw = ok (.Ok st')) :
    raw.command = .AuthChallenge ∧ (authChallenge (nats raw.body.val)).isSome ∧
    st'.certs = st.certs ∧ st'.target = st.target ∧ st'.sent = st.sent ∧
    st'.version = st.version := by
  unfold channel.AwaitChallenge.on_challenge at h
  crunch
  all_goals (try (exact absurd h (from_res_ne _ _ _)))
  all_goals (try (simp at h; done))
  all_goals (simp only [ok.injEq, core.result.Result.Ok.injEq] at h)
  all_goals subst_vars
  all_goals (simp only [branch_ok] at *)
  all_goals subst_vars
  refine ⟨expect_ok (by assumption), ?_, by first | rfl | trivial, by first | rfl | trivial,
    by first | rfl | trivial, by first | rfl | trivial⟩
  have ha := spec_ok_eq (auth_challenge_parse_spec raw.body) (by assumption)
  simp only [authView, Option.some.injEq] at ha
  rw [← ha]; rfl

/-- What opening a channel to `target` requires of the relay's CERTS (`c`), the TLS certificate
digest `tls` and the time `nowS` in seconds, for identities `ids`: tor-spec's chain
(`ChainSpec`), identities that are the ones `target` names, and three certificates none of which
had expired. -/
def Accepted (c : link.Certs) (target : channel.Target) (tls : Array Std.U8 32#usize) (nowS : Nat)
    (ids : channel.RelayIds) : Prop :=
  ChainSpec c tls ids ∧
  (∀ id, target.ed_id = some id → id = ids.ed_id) ∧
  (∀ id, target.rsa_id = some id → id = ids.rsa_id) ∧
  ∃ (sb cb tb : Slice Std.U8) (sc tc : cert.EdCert) (xc : cert.RsaCrossCert),
    link.Certs.only c channel.CERT_TYPE_IDENTITY_V_SIGNING = ok (.Ok sb) ∧
    cert.EdCert.parse sb = ok (.Ok sc) ∧
    link.Certs.only c channel.CERT_TYPE_RSA_ID_V_IDENTITY = ok (.Ok cb) ∧
    cert.RsaCrossCert.parse cb = ok (.Ok xc) ∧
    link.Certs.only c channel.CERT_TYPE_SIGNING_V_TLS = ok (.Ok tb) ∧
    cert.EdCert.parse tb = ok (.Ok tc) ∧
    nowS ≤ sc.expiration_hours.val * 3600 ∧ nowS ≤ xc.expiration_hours.val * 3600 ∧
    nowS ≤ tc.expiration_hours.val * 3600

/-- `verify` returns identities only for a chain `Accepted` at `now`. -/
theorem verify_accepted (c : link.Certs) (target : channel.Target)
    (tls : Array Std.U8 32#usize) (now : Std.U64) (skew : channel.Skew) (ids : channel.RelayIds)
    (h : channel.verify c target tls now skew = ok (.Ok ids)) :
    Accepted c target tls now.val ids :=
  ⟨verify_spec c target tls now skew ids h, verify_target c target tls now skew ids h⟩

theorem div_ms {x i : Std.U64} (h : x / channel.MS_PER_S = ok i) : i.val = x.val / 1000 := by
  have hs : x / channel.MS_PER_S ⦃ y => y.val = x.val / 1000 ⦄ := by
    unfold channel.MS_PER_S
    step*
  rw [h, WP.spec_ok] at hs
  exact hs

/-- What `on_netinfo` does once it has read NETINFO and settled the skew. -/
def netinfoTail (st : channel.AwaitNetinfo) (tls : Array Std.U8 32#usize) (now : channel.Clock)
    (out : alloc.vec.Vec Std.U8) (skew : channel.Skew) :
    Result ((core.result.Result channel.Opened channel.ChannelError) × (alloc.vec.Vec Std.U8)) := do
  let s := alloc.vec.Vec.deref st.certs
  let r2 ← link.Certs.parse s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue c =>
    let i ← now.wall_ms / channel.MS_PER_S
    let r3 ← channel.verify c st.target tls i skew
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v ← link.Netinfo.client_body st.target.address
      let s1 := alloc.vec.Vec.deref v
      let out1 ← cell.encode_fixed 0#u32 cell.Command.Netinfo s1 out
      ok (core.result.Result.Ok { version := st.version, ids := val1, skew }, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          channel.Opened (core.convert.FromSame channel.ChannelError) residual
      ok (r4, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        channel.Opened channel.ChannelError.Insts.CoreConvertFromLinkError residual
    ok (r3, out)

theorem from_res_pair_ne {E E' : Type} (inst : core.convert.From E' E)
    (r : core.result.Result Never E) (out out' : alloc.vec.Vec Std.U8) (o : channel.Opened) :
    (do
      let x ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        channel.Opened inst r
      ok (x, out)) ≠ ok (.Ok o, out') := by
  intro h
  obtain ⟨x, hx, h⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at h
  rw [h.1] at hx
  exact from_res_ne inst r o hx

theorem netinfo_tail_ok (st : channel.AwaitNetinfo) (tls : Array Std.U8 32#usize)
    (now : channel.Clock) (out : alloc.vec.Vec Std.U8) (skew : channel.Skew) (o : channel.Opened)
    (out' : alloc.vec.Vec Std.U8) (h : netinfoTail st tls now out skew = ok (.Ok o, out')) :
    o.version = st.version ∧ ∃ c, link.Certs.parse (alloc.vec.Vec.deref st.certs) = ok (.Ok c) ∧
      Accepted c st.target tls (now.wall_ms.val / 1000) o.ids := by
  unfold netinfoTail at h
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact absurd h (from_res_pair_ne _ _ _ _ _)
  | Ok c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨r3, hr3, h⟩ := bind_ok_inv h
    cases r3 with
    | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact absurd h (from_res_pair_ne _ _ _ _ _)
    | Ok ids =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨v, -, h⟩ := bind_ok_inv h
      obtain ⟨out1, -, h⟩ := bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨rfl, c, hr2, ?_⟩
      have ha := verify_accepted c st.target tls i skew ids hr3
      rwa [div_ms hi] at ha

/-- `on_netinfo` opens the channel only from a NETINFO cell whose body `Spec.Link.netinfo`
reads, and only when the CERTS body `on_certs` kept parses to certificates `Accepted` for the
target at the wall clock's second: the identities it opens with are the ones the chain
certifies and the caller asked for. -/
theorem on_netinfo_ok (st : channel.AwaitNetinfo) (raw : cell.RawCell)
    (tls : Array Std.U8 32#usize) (now : channel.Clock) (out : alloc.vec.Vec Std.U8)
    (o : channel.Opened) (out' : alloc.vec.Vec Std.U8)
    (h : channel.AwaitNetinfo.on_netinfo st raw tls now out = ok (.Ok o, out')) :
    raw.command = .Netinfo ∧ (netinfo (nats raw.body.val)).isSome ∧ o.version = st.version ∧
    ∃ c, link.Certs.parse (alloc.vec.Vec.deref st.certs) = ok (.Ok c) ∧
      Accepted c st.target tls (now.wall_ms.val / 1000) o.ids := by
  unfold channel.AwaitNetinfo.on_netinfo at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact absurd h (from_res_pair_ne _ _ _ _ _)
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    cases r1 with
    | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact absurd h (from_res_pair_ne _ _ _ _ _)
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      have hn := spec_ok_eq (netinfo_parse_spec raw.body) hr1
      have hs : (netinfo (nats raw.body.val)).isSome := by rw [← hn]; rfl
      refine ⟨expect_ok hr, hs, ?_⟩
      split at h
      · exact netinfo_tail_ok st tls now out _ o out' h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        exact netinfo_tail_ok st tls now out _ o out' h

end AnonRpcTor.Proofs.ChannelOpen
