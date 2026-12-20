/-
`link.rs` (`src/link.rs`) against tor-spec's link handshake bodies (`Spec.Link`). For every
input, `read_cert`, `AuthChallenge::parse` and `read_address` read one CERTS certificate, the
AUTH_CHALLENGE body and one NETINFO address as the specification does. `write_address` and
`Netinfo::client_body` write as the specification writes, and reading a written address gives
it back.

`negotiate`, `Certs::parse`, `Netinfo::parse` and `versions_body` loop over iterators or return
early from loops, which Aeneas can't extract; the parity vectors check them against the models
in `AnonRpcTor.Parity.Link`.
-/
import AnonRpcTor.Proofs.Relay
import AnonRpcTor.Spec.Link

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec AnonRpcTor.Spec.Link

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- A certificate read's result as the specification's: the type, the octets and the rest of
the reader, or `none` for `Truncated`. -/
def certView : core.result.Result link.CertEntry wire.Truncated → wire.Reader →
    Option ((Nat × List Nat) × List Nat)
  | .Ok c, r => some ((c.cert_type.val, nats c.body.val), nats r.rest.val)
  | .Err _, _ => none

/-- `read_cert` reads one certificate as `Spec.Link.readCert` does, for every reader. -/
theorem read_cert_spec (r : wire.Reader) :
    link.read_cert r ⦃ res r' => certView res r' = readCert (nats r.rest.val) ⦄ := by
  unfold link.read_cert
  simp only [u8_eq, bind_ok]
  by_cases h1 : 1 ≤ r.rest.val.length
  · obtain ⟨x, l, hxl⟩ := List.exists_cons_of_length_pos (by omega : 0 < r.rest.val.length)
    simp only [h1, ↓reduceDIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, u16_eq]
    simp only [hxl, List.drop_one, List.tail_cons, List.getElem_cons_zero]
    by_cases h2 : 2 ≤ l.length
    · simp [h2, take_eq, u16_make_be, lift]
      by_cases hn : be ((nats l).take 2) ≤ l.length - 2
      · simp only [nats] at hn
        simp [hn, certView, readCert, nats, h2]
      · simp only [nats] at hn
        simp [hn, certView, readCert, nats]
    · simp [h2, certView, readCert, nats]
  · have h0 : r.rest.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [certView, readCert, nats, h0]

/-- An AUTH_CHALLENGE parse's result as the specification's, with `Truncated` as `none`;
`none` for an error the specification has no name for. -/
def authView : core.result.Result link.AuthChallenge link.LinkError →
    Option (Option (List Nat × Nat))
  | .Ok a => some (some (nats a.challenge.val, a.methods.val))
  | .Err .Truncated => some none
  | .Err _ => none

/-- `AuthChallenge::parse` reads every body as `Spec.Link.authChallenge` does; its only refusal
is `Truncated`. -/
theorem auth_challenge_parse_spec (body : Slice Std.U8) :
    link.AuthChallenge.parse body ⦃ r =>
      authView r = some (authChallenge (nats body.val)) ⦄ := by
  unfold link.AuthChallenge.parse
  simp only [wire.Reader.new, array_eq, bind_ok]
  by_cases h32 : 32 ≤ body.val.length
  · simp [h32, u16_eq]
    by_cases h34 : 2 ≤ body.val.length - 32
    · simp [h34, lift]
      step*
      have hv : i1.val = 2 * be ((nats body.val).drop 32 |>.take 2) := by
        rw [i1_post, core.convert.num.FromUsizeU16.from_val_eq, u16_make_be]
        simp [nats, List.map_take, List.map_drop]; ring
      by_cases hm : i1.val ≤ body.val.length - 34
      · obtain ⟨s, rfl, -, -⟩ := r2_post (by simp [Slice.length]; omega)
        rw [hv] at hm
        simp [authView, authChallenge, hm, nats, List.map_take, List.map_drop, u16_make_be]
        omega
      · obtain ⟨rfl, -⟩ := r2_post1 (by simp [Slice.length]; omega)
        rw [hv] at hm
        simp [authView, authChallenge, hm, link.LinkError.Insts.CoreConvertFromTruncated.from]
    · simp [h34, authView, authChallenge, link.LinkError.Insts.CoreConvertFromTruncated.from]
      omega
  · simp [h32, authView, authChallenge, link.LinkError.Insts.CoreConvertFromTruncated.from]
    omega

/-- An address read's result as the specification's: the address and the rest of the reader, or
`none` for an error. -/
def addrView : core.result.Result link.NetAddress link.LinkError → wire.Reader →
    Option (Link.Addr × List Nat)
  | .Ok (.V4 a), r => some (.v4 (nats a.val), nats r.rest.val)
  | .Ok (.V6 a), r => some (.v6 (nats a.val), nats r.rest.val)
  | .Ok .Other, r => some (.other, nats r.rest.val)
  | .Err _, _ => none

/-- `read_address` reads one NETINFO address as `Spec.Link.readAddr` does, for every reader. -/
theorem read_address_spec (r : wire.Reader) :
    link.read_address r ⦃ res r' => addrView res r' = readAddr (nats r.rest.val) ⦄ := by
  unfold link.read_address
  simp only [u8_eq, bind_ok]
  by_cases h1 : 1 ≤ r.rest.val.length
  · obtain ⟨x, l, hxl⟩ := List.exists_cons_of_length_pos (by omega : 0 < r.rest.val.length)
    simp only [h1, ↓reduceDIte, core.result.Result.Insts.CoreOpsTry.branch]
    simp only [hxl, List.drop_one, List.tail_cons, List.getElem_cons_zero]
    by_cases h2 : 1 ≤ l.length
    · obtain ⟨y, l', hyl⟩ := List.exists_cons_of_length_pos (by omega : 0 < l.length)
      by_cases hn : y.val ≤ l'.length
      · simp [hyl, lift, take_eq, core.convert.num.FromUsizeU8.from_val_eq, hn]
        split <;> (try split) <;>
          simp_all [core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err,
            addrView, readAddr, classify, nats, Slice.length, List.map_take, List.map_drop]
        all_goals try (first | decide | (intro h; exact absurd h (by decide)))
        rename_i h4 h6
        have v4 : ((4#8#uscalar : Std.U8)).val = 4 := rfl
        have v6 : ((6#8#uscalar : Std.U8)).val = 6 := rfl
        simp [v4, v6] at h4 h6
        simp [h4, h6]
      · simp [hyl, lift, take_eq, core.convert.num.FromUsizeU8.from_val_eq, hn, addrView, readAddr,
          nats, link.LinkError.Insts.CoreConvertFromTruncated.from]
    · have h0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [addrView, readAddr, nats, h0, link.LinkError.Insts.CoreConvertFromTruncated.from]
  · have h0 : r.rest.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [addrView, readAddr, nats, h0, link.LinkError.Insts.CoreConvertFromTruncated.from]

/-- An extracted address as the specification's. -/
def netAddrView : link.NetAddress → Link.Addr
  | .V4 a => .v4 (nats a.val)
  | .V6 a => .v6 (nats a.val)
  | .Other => .other

theorem netAddrView_valid (a : link.NetAddress) : (netAddrView a).Valid := by
  cases a <;> simp [netAddrView, Link.Addr.Valid, nats]

/-- `write_address` appends the address as `Spec.Link.writeAddr` writes it. -/
@[step] theorem write_address_spec (a : link.NetAddress) (out : alloc.vec.Vec Std.U8)
    (h : out.length + 18 ≤ Usize.max) :
    link.write_address a out ⦃ v =>
      nats v.val = nats out.val ++ writeAddr (netAddrView a) ⦄ := by
  unfold link.write_address
  cases a <;> simp only [lift, bind_ok] <;> step* <;>
    simp_all [netAddrView, writeAddr, nats, Array.to_slice, Array.repeat, Slice.length]
  omega

theorem writeAddr_length (a : link.NetAddress) : (writeAddr (netAddrView a)).length ≤ 18 := by
  cases a <;> simp [netAddrView, writeAddr, nats]

/-- `Netinfo::client_body` is the body `Spec.Link.clientNetinfo` gives. -/
theorem client_body_spec (a : link.NetAddress) :
    link.Netinfo.client_body a ⦃ v => nats v.val = clientNetinfo (netAddrView a) ⦄ := by
  unfold link.Netinfo.client_body
  simp only [lift, bind_ok]
  step*
  all_goals have hb : body.val.length = 4 := by simp [body_post, Array.to_slice]
  · scalar_tac
  · have hl := congrArg List.length body1_post
    have := writeAddr_length a
    simp at hl
    scalar_tac
  · have h0 := u32_to_be 0#u32
    simp only [nats] at body1_post h0
    simp_all [clientNetinfo, nats, Array.to_slice]

/-- `read_address` gives back every address `write_address` wrote, with the octets after it. -/
theorem read_write_address (a : link.NetAddress) (rest : List Nat) :
    readAddr (writeAddr (netAddrView a) ++ rest) = some (netAddrView a, rest) :=
  readAddr_writeAddr _ _ (netAddrView_valid a)

end AnonRpcTor.Proofs
