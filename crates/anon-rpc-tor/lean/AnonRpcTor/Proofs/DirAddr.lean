/-
A router status entry's `a` items (`src/dir/consensus.rs`): an entry `router_status` returns has
at most `ADDRESSES_MAX` addresses, each the address that the first argument of an `a` line of the
text writes (`Spec.Netdoc.SockText`), read through `core::net`'s `SocketAddr` parser. Partial correctness (`OkSpec`), as for the rest
of the lexer.
-/
import AnonRpcTor.Proofs.DirProto
import AnonRpcTor.Proofs.DirSock

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false

theorem addresses_max_eq : dir.ADDRESSES_MAX = 64#usize := by unfold dir.ADDRESSES_MAX; rfl

/-- `parse` of a socket address takes the first argument and reads it whole with `readSocket`. -/
theorem parse_socket (a : dir.lex.Args) (ha : asciiBounded (nats a.rest.val)) (field : Str)
    (x : core.net.socket_addr.SocketAddr) (a1 : dir.lex.Args)
    (h : dir.args.parse core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError
      a field = ok (.Ok x, a1)) :
    ∃ w : List Std.U8, (nextArg (nats a.rest.val)).1 = some (nats w) ∧ readSocket w = some (x, []) := by
  unfold dir.args.parse at h
  obtain ⟨⟨r0, a2⟩, hnx, h⟩ := bind_eq_ok h
  unfold dir.args.next at hnx
  obtain ⟨⟨o, a3⟩, hn, hnx⟩ := bind_eq_ok hnx
  have hs := (okSpec_of_eq (next_arg_spec a ha) hn).1
  cases o with
  | none =>
    change ok _ = ok _ at hnx
    simp only [ok.injEq, Prod.mk.injEq] at hnx
    obtain ⟨rfl, rfl⟩ := hnx
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | some arg =>
    change ok _ = ok _ at hnx
    simp only [ok.injEq, Prod.mk.injEq] at hnx
    obtain ⟨rfl, rfl⟩ := hnx
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    simp only [core.str.Str.parse,
      core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError,
      core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str,
      ok.injEq] at hr1
    refine ⟨arg.val, by rw [← hs]; rfl, ?_⟩
    cases r1 with
    | Err e => simp at h
    | Ok v =>
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      rw [← h.1]
      unfold parseWith at hr1
      split at hr1
      · rename_i a' heq
        simp only [core.result.Result.Ok.injEq] at hr1
        rw [heq, hr1]
      · simp at hr1

set_option hygiene false in
/-- Take a returned value apart through its binds, `if`s and `match`es. -/
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

/-- What `RouterScan`'s `item` leaves as the addresses: the ones before, or, for an `a` item when
fewer than `ADDRESSES_MAX` are held, those and the address `parse` read from its arguments. -/
theorem router_item_addresses (s : dir.consensus.RouterScan) (i : dir.lex.Item)
    (r : core.result.Result Unit dir.ParseError) (s' : dir.consensus.RouterScan)
    (h : dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i = ok (r, s')) :
    s'.items.addresses = s.items.addresses ∨
      nats i.keyword.val = [97] ∧ s.items.addresses.val.length < 64 ∧
        ∃ (x : core.net.socket_addr.SocketAddr) (a1 : dir.lex.Args),
          dir.args.parse core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError
            { rest := i.args } (toStr "a") = ok (.Ok x, a1) ∧
          s'.items.addresses.val = s.items.addresses.val ++ [x] := by
  unfold dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item at h
  simp only [dir.lex.Item.impl.args, str_eq_ok, bind_ok, lit_m, lit_a, lit_s, lit_v, lit_pr,
    lit_w, lit_p, lit_id, lit_stats] at h
  by_cases hs : nats i.keyword.val = [97]
  · simp only [hs, decide_true, ite_true] at h
    simp (config := { decide := true }) only [ite_false, decide_false, Bool.false_eq_true] at h
    rw [addresses_max_eq] at h
    by_cases hm : alloc.vec.Vec.len s.items.addresses ≥ 64#usize
    · rw [if_pos hm] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      left; rw [← h.2]
    · rw [if_neg hm] at h
      have hlt : s.items.addresses.val.length < 64 := by
        have := hm
        simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val] at this
        have h64 : (64#usize : Std.Usize).val = 64 := rfl
        rw [h64] at this
        simpa [alloc.vec.Vec.length] using this
      obtain ⟨⟨r0, a1⟩, hp, h⟩ := bind_eq_ok h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      cases r0 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
        simp only at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp only [ok.injEq, Prod.mk.injEq] at h
        left; rw [← h.2]
      | Ok x =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
        simp only at h
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp only [ok.injEq, Prod.mk.injEq] at h
        right
        refine ⟨hs, hlt, x, a1, hp, ?_⟩
        have hv' := post_of_eq (alloc.vec.Vec.push_spec s.items.addresses x (by scalar_tac)) hv
        rw [← h.2]
        exact hv'
  · left
    simp only [hs, decide_false, Bool.false_eq_true, ite_false] at h
    crunch
    all_goals (simp at h; obtain ⟨_, h⟩ := h; subst h)
    all_goals (first
      | rfl
      | (simp; done)
      | (have hc := check_items _ _ _ _ (by assumption); simp [hc]))

theorem ascii_a : ascii "a" = [97] := by decide

/-- The addresses a router scan holds are at most `ADDRESSES_MAX`, each the first argument of an
`a` line of `T`, read whole as a socket address. -/
def AddrFrom (T : Str) (sc : dir.consensus.RouterScan) : Prop :=
  sc.items.addresses.val.length ≤ 64 ∧ ∀ x ∈ sc.items.addresses.val, ∃ i : dir.lex.Item,
    StrIn i.line T ∧ nats i.keyword.val = ascii "a" ∧
    ∃ w : List Std.U8, (nextArg (nats i.args.val)).1 = some (nats w) ∧ readSocket w = some (x, [])

theorem router_item_addresses_from (T : Str) (ha : asciiBounded (nats T.val))
    (s : dir.consensus.RouterScan) (i : dir.lex.Item) (hs : AddrFrom T s)
    (hin : StrIn i.line T) (hk : KasShape i) :
    OkSpec (dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i)
      (fun x => AddrFrom T x.2) := by
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨r, s'⟩ hx
  rcases router_item_addresses s i r s' hx with he | ⟨hkw, hlt, x, a1, hp, he⟩
  · rw [AddrFrom, he]; exact hs
  · have hargs := item_args_ascii ha hin hk
    obtain ⟨w, hw, hr⟩ := parse_socket { rest := i.args } hargs _ x a1 hp
    refine ⟨by rw [he]; simp; omega, fun y hy => ?_⟩
    rw [he] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hs.2 y hy
    · simp only [List.mem_singleton] at hy; subst hy
      exact ⟨i, hin, by rw [ascii_a]; exact hkw, w, hw, hr⟩

/-- An entry `router_status` returns has at most `addressesMax` addresses, each the address
that the first argument of an `a` line of the text writes (dir-spec §3.4.1, `or-address`; RFC 3986
§3.2.2). -/
theorem router_status_addresses (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (ha : asciiBounded (nats lexer.text.val))
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    rs.addresses.val.length ≤ addressesMax ∧ ∀ x ∈ rs.addresses.val, ∃ i : dir.lex.Item,
      StrIn i.line lexer.text ∧ nats i.keyword.val = ascii "a" ∧
      ∃ w, (nextArg (nats i.args.val)).1 = some w ∧ ∃ s, SockText w s ∧ x = sockOf s := by
  obtain ⟨l1, l2, s0, s1, hl1, -, -, -, -, -, ha0, hsec, -, -, -, -, ha1, -⟩ :=
    router_status_section lexer scan rs l sc h
  have hP := (okSpec_of_eq (section_kas _ (AddrFrom lexer.text) l1
    (fun s i hs hin hk => router_item_addresses_from lexer.text ha s i hs (hl1 ▸ hin) hk) s0
    ⟨by rw [ha0]; simp, by intro x hx; rw [ha0] at hx; cases hx⟩) hsec).2
  rw [ha1]
  refine ⟨hP.1, fun x hx => ?_⟩
  obtain ⟨i, hin, hkw, w, hw, hr⟩ := hP.2 x hx
  exact ⟨i, hin, hkw, nats w, hw, (readSocket_iff w x).mp hr⟩

end AnonRpcTor.Proofs.Dir
