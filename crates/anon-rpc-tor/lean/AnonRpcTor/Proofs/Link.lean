/-
`link.rs` (`src/link.rs`) against tor-spec's link handshake bodies (`Spec.Link`). For every
input, `read_cert`, `AuthChallenge::parse` and `read_address` read one CERTS certificate, the
AUTH_CHALLENGE body and one NETINFO address as the specification does. `write_address` and
`Netinfo::client_body` write as the specification writes, and reading a written address gives
it back. `versions_body` is the VERSIONS body that lists `LINK_VERSIONS`.

`negotiate`, `Certs::parse` and `Netinfo::parse` loop over iterators or return early from
loops, which Aeneas can't extract; the parity vectors check them against the models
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
  simp only [wire.Reader.new, array_eq, bind_ok, link.AUTH_METHOD_LEN]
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

theorem readAddr_eq (b : List Nat) : readAddr b =
    if h : 2 ≤ b.length then
      if b[1] ≤ b.length - 2 then
        some (classify b[0] ((b.drop 2).take b[1]), (b.drop 2).drop b[1])
      else none
    else none := by
  match b with
  | [] => simp [readAddr]
  | [_] => simp [readAddr]
  | t :: l :: rest => simp [readAddr]

/-- `read_address` reads one NETINFO address as `Spec.Link.readAddr` does, for every reader. -/
theorem read_address_spec (r : wire.Reader) :
    link.read_address r ⦃ res r' => addrView res r' = readAddr (nats r.rest.val) ⦄ := by
  unfold link.read_address
  rw [readAddr_eq]
  simp only [u8_eq, bind_ok]
  by_cases h1 : 1 ≤ r.rest.val.length
  swap
  · simp [h1, addrView, nats, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      link.LinkError.Insts.CoreConvertFromTruncated.from]
    omega
  simp only [h1, ↓reduceDIte, core.result.Result.Insts.CoreOpsTry.branch]
  by_cases h2 : 1 ≤ r.rest.val.length - 1
  swap
  · simp [h2, addrView, nats,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      link.LinkError.Insts.CoreConvertFromTruncated.from]
    omega
  have h2' : 2 ≤ r.rest.val.length := by omega
  simp [h2, h2', lift, core.convert.num.FromUsizeU8.from_val_eq, take_eq]
  by_cases hn : (r.rest.val[1]).val ≤ r.rest.val.length - 2
  swap
  · have hn' : ¬ (r.rest.val[1]).val ≤ r.rest.val.length - 1 - 1 := by omega
    simp [hn, hn', addrView, link.LinkError.Insts.CoreConvertFromTruncated.from]
  have hn' : (r.rest.val[1]).val ≤ r.rest.val.length - 1 - 1 := by omega
  simp [hn, hn']
  have v4 : ((4#8#uscalar : Std.U8)).val = 4 := rfl
  have v6 : ((6#8#uscalar : Std.U8)).val = 6 := rfl
  have v16 : ((16#8#uscalar : Std.U8)).val = 16 := rfl
  have hne : ∀ (x : Std.U8) (k : Std.U8), (x = k → False) → x.val ≠ k.val :=
    fun x k h hv => h (UScalar.eq_of_val_eq hv)
  have hmin : min (r.rest.val[1]).val (r.rest.val.length - 2) = (r.rest.val[1]).val := by omega
  split
  · rename_i h4
    split
    · rename_i h44
      have hle : 4 ≤ r.rest.val.length - 1 - 1 := by have := hn; rw [h44, v4] at this; omega
      simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, hle,
        core.result.Result.map_err, addrView, classify, nats, h4, h44, v4, List.map_drop]
      have h2l : 4 ≤ r.rest.val.length - 2 := by omega
      simp [h2l, ← List.drop_one, List.drop_drop]
    · rename_i h44
      have h1' : (r.rest.val[1]).val ≠ 4 := by simpa [v4] using hne _ _ h44
      simp [addrView, classify, nats, h4, v4, List.map_drop, hmin, h1']
      omega
  · rename_i h6
    split
    · rename_i h616
      have hle : 16 ≤ r.rest.val.length - 1 - 1 := by have := hn; rw [h616, v16] at this; omega
      simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, hle,
        core.result.Result.map_err, addrView, classify, nats, h6, h616, v6, v16, List.map_drop]
      have h2l : 16 ≤ r.rest.val.length - 2 := by omega
      simp [h2l, ← List.drop_one, List.drop_drop]
    · rename_i h616
      have h1' : (r.rest.val[1]).val ≠ 16 := by simpa [v16] using hne _ _ h616
      simp [addrView, classify, nats, h6, v6, List.map_drop, hmin, h1']
      omega
  · rename_i h4 h6
    have h4' : (r.rest.val[0]).val ≠ 4 := by simpa [v4] using hne _ _ h4
    have h6' : (r.rest.val[0]).val ≠ 6 := by simpa [v6] using hne _ _ h6
    simp [addrView, classify, nats, List.map_drop, h4', h6']
    omega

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
  simp only [link.ADDRESS_TYPE_IPV4, link.IPV4_LEN, link.ADDRESS_TYPE_IPV6, link.IPV6_LEN]
  cases a <;> simp only [lift, bind_ok] <;> step* <;>
    simp_all [netAddrView, writeAddr, nats, Array.to_slice, Array.repeat]

theorem writeAddr_length (a : link.NetAddress) :
    2 ≤ (writeAddr (netAddrView a)).length ∧ (writeAddr (netAddrView a)).length ≤ 18 := by
  cases a <;> simp [netAddrView, writeAddr, nats]

/-- `Netinfo::client_body` is the body `Spec.Link.clientNetinfo` gives. -/
theorem client_body_spec (a : link.NetAddress) :
    link.Netinfo.client_body a ⦃ v => nats v.val = clientNetinfo (netAddrView a) ⦄ := by
  unfold link.Netinfo.client_body
  simp only [lift, bind_ok, link.NETINFO_TIME_LEN, link.ADDRESS_HEADER_LEN, link.ADDRESS_COUNT_LEN,
    cell.CELL_BODY_LEN]
  step*
  all_goals have hb : body.val.length = 4 := by simp [body_post, Array.to_slice]
  · scalar_tac
  all_goals have hl := congrArg List.length body1_post
  all_goals have hw := writeAddr_length a
  all_goals simp only [nats, List.length_map, List.length_append, hb] at hl
  · scalar_tac
  · simp [alloc.vec.Vec.len, body2_post]; omega
  · simp [alloc.vec.Vec.len, body2_post]; omega
  · have h0 := u32_to_be 0#u32
    simp only [nats] at body1_post h0
    simp_all [clientNetinfo, nats, Array.to_slice]

/-- `read_address` gives back every address `write_address` wrote, with the octets after it. -/
theorem read_write_address (a : link.NetAddress) (rest : List Nat) :
    readAddr (writeAddr (netAddrView a) ++ rest) = some (netAddrView a, rest) :=
  readAddr_writeAddr _ _ (netAddrView_valid a)

/-- `versions_body` is the VERSIONS body that lists `LINK_VERSIONS`. -/
theorem versions_body_spec :
    link.versions_body ⦃ b => nats b.val = versionsBody (link.LINK_VERSIONS.val.map (·.val)) ⦄ := by
  unfold link.versions_body
  have h4 := u16_to_be (link.LINK_VERSIONS.val[0]!)
  have h5 := u16_to_be (link.LINK_VERSIONS.val[1]!)
  simp only [link.LINK_VERSIONS] at h4 h5 ⊢
  simp [lift, Array.index_usize, versionsBody, nats, Array.make] at h4 h5 ⊢
  rw [← h4, ← h5]
  generalize core.num.U16.to_be_bytes 4#u16 = a, core.num.U16.to_be_bytes 5#u16 = c
  obtain ⟨a0, a1, ha⟩ := List.length_eq_two.mp (by simp : a.val.length = 2)
  obtain ⟨c0, c1, hc⟩ := List.length_eq_two.mp (by simp : c.val.length = 2)
  simp [ha, hc]

end AnonRpcTor.Proofs
