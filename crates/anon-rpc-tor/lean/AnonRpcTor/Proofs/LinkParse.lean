/-
`link.rs`'s loops against tor-spec's link handshake bodies (`Spec.Link`): `Certs::parse` reads
the CERTS body's `N` certificates as `readCerts` does and keeps the octets they span,
`Netinfo::parse` reads a NETINFO body as `netinfo` does, and `negotiate` picks the highest
version both sides list, as `Spec.Link.negotiate` does over `LINK_VERSIONS`.
-/
import AnonRpcTor.Proofs.Link
import AnonRpcTor.Proofs.HsXorInto

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.LinkParse

open AnonRpcTor.Spec AnonRpcTor.Spec.Link AnonRpcTor.Proofs

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The octets after `k` certificates, or `none` when the body ends first. -/
def certsRest (k : Nat) (b : List Nat) : Option (List Nat) := (readCerts k b).map Prod.snd

theorem certsRest_zero (b : List Nat) : certsRest 0 b = some b := rfl

theorem certsRest_succ (k : Nat) (b : List Nat) :
    certsRest (k + 1) b = match readCert b with
      | some (_, rest) => certsRest k rest
      | none => none := by
  unfold certsRest
  simp only [readCerts]
  cases readCert b with
  | none => rfl
  | some p =>
    obtain ⟨c, rest⟩ := p
    show Option.map Prod.snd ((readCerts k rest).bind fun x => some (c :: x.1, x.2)) =
      Option.map Prod.snd (readCerts k rest)
    cases readCerts k rest <;> rfl

/-- The certificate loop: `whole` exactly when the `N - i` certificates left fit, and then the
reader is past them. -/
theorem parse_loop_spec (iter : core.ops.range.Range Std.U8) (reader : wire.Reader) :
    link.Certs.parse_loop iter reader ⦃ r =>
      match certsRest (iter.end.val - iter.start.val) (nats reader.rest.val) with
      | some R => r.2 = true ∧ nats r.1.rest.val = R
      | none => r.2 = false ⦄ := by
  unfold link.Certs.parse_loop
  generalize hT : certsRest (iter.end.val - iter.start.val) (nats reader.rest.val) = T
  apply loop.spec_decr_nat
    (fun (s : core.ops.range.Range Std.U8 × wire.Reader) => s.1.end.val - s.1.start.val)
    (fun s => s.1.end = iter.end ∧ certsRest (s.1.end.val - s.1.start.val) (nats s.2.rest.val) = T)
  · rintro ⟨it, rd⟩ ⟨he, hI⟩
    unfold link.Certs.parse_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_U8_some_spec it hlt as ⟨o, it1, ho, hs1, he1⟩
      subst ho
      simp only
      step with read_cert_spec rd as ⟨res, rd1, hres⟩
      have hk : it.end.val - it.start.val = (it.end.val - it1.start.val) + 1 := by omega
      rw [hk, certsRest_succ] at hI
      cases res with
      | Ok c =>
        simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        rw [← hres] at hI
        simp only [he1]
        refine ⟨he, by simpa [certView] using hI, by omega⟩
      | Err e =>
        simp only [core.result.Result.is_err, bind_ok, ↓reduceIte]
        rw [← hres] at hI
        simp only [certView] at hI
        subst hI
        simp [WP.spec_ok]
    · step with core.iter.range.IteratorRange.next_U8_none_spec it (by omega) as ⟨o, it1, ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have h0 : it.end.val - it.start.val = 0 := by omega
      rw [h0, certsRest_zero] at hI
      subst hI
      simp
  · exact ⟨rfl, hT⟩

theorem readCert_drop {b : List Nat} {c : Nat × List Nat} {rest : List Nat}
    (h : readCert b = some (c, rest)) : ∃ j ≤ b.length, rest = b.drop j := by
  match b with
  | [] => simp [readCert] at h
  | t :: l =>
    simp only [readCert] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      refine ⟨1 + 2 + be (l.take 2), by simp; omega, ?_⟩
      simp [List.drop_drop]
    · simp at h

theorem certsRest_drop (k : Nat) (b R : List Nat) (h : certsRest k b = some R) :
    ∃ j ≤ b.length, R = b.drop j := by
  induction k generalizing b with
  | zero => rw [certsRest_zero] at h; cases h; exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    rw [certsRest_succ] at h
    split at h
    · rename_i c rest hc
      obtain ⟨j, hj, rfl⟩ := readCert_drop hc
      obtain ⟨j', hj', rfl⟩ := ih _ h
      refine ⟨j + j', by simp at hj'; omega, by simp [List.drop_drop]⟩
    · simp at h

/-- A CERTS parse's result: the count and the octets the certificates span, or `none`. -/
def certsView : core.result.Result link.Certs link.LinkError → Option (Nat × List Nat)
  | .Ok c => some (c.count.val, nats c.entries.val)
  | .Err _ => none

/-- `Certs::parse` accepts a CERTS body exactly when its `N` certificates fit, and then keeps
`N` and the octets they span; it refuses every other body as truncated. -/
theorem certs_parse_spec (body : Slice Std.U8) :
    link.Certs.parse body ⦃ r =>
      match nats body.val with
      | n :: rest => match certsRest n rest with
        | some R => ∃ E, certsView r = some (n, E) ∧ E ++ R = rest
        | none => r = .Err .Truncated
      | [] => r = .Err .Truncated ⦄ := by
  unfold link.Certs.parse
  simp only [wire.Reader.new, u8_eq, bind_ok]
  by_cases h1 : 1 ≤ body.val.length
  swap
  · have h0 : body.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [h0, nats, link.LinkError.Insts.CoreConvertFromTruncated.from]
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_length_pos (by omega : 0 < body.val.length)
  simp only [h1, ↓reduceDIte, core.result.Result.Insts.CoreOpsTry.branch, wire.Reader.remaining,
    Slice.len, bind_ok]
  have hstart : body.length - (Slice.from (body.val.drop 1) (by scalar_tac)).length = 1 := by
    simp [Slice.length]; omega
  step with UScalar.sub_spec as ⟨start, hs⟩
  step with parse_loop_spec as ⟨rd2, whole, hloop⟩
  simp only [hxl, nats, List.map_cons, List.drop_one, List.tail_cons, List.getElem_cons_zero,
    Slice.from_val, Usize.ofNatCore_val_eq] at hloop hs ⊢
  simp only [Nat.sub_zero] at hloop
  split at hloop
  · rename_i R hR
    obtain ⟨hw, hrest⟩ := hloop
    subst hw
    obtain ⟨j, hj, hRj⟩ := certsRest_drop _ _ _ hR
    simp only [↓reduceIte]
    have hlen : rd2.rest.val.length = l.length - j := by
      have := congrArg List.length hrest; simp [hRj] at this; omega
    step with UScalar.sub_spec as ⟨e, he⟩
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, Slice.length]
    have hs1 : start.val = 1 := by rw [hs]; simp
    have he1 : e.val = 1 + j := by
      simp only [Usize.ofNatCore_val_eq] at he; rw [he, hlen]; simp at hj ⊢; omega
    rw [if_pos (by
      refine ⟨?_, ?_⟩
      · show start.val ≤ e.val
        omega
      · rw [he1, hxl]; simp at hj ⊢; omega)]
    simp only [core.option.Option.ok_or, bind_ok, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [hs1, he1, hxl, hRj, List.slice, nats, Slice.from_val]
    simp only [List.drop_one, List.tail_cons, Nat.add_sub_cancel_left, ← List.map_drop,
      ← List.map_append, List.take_append_drop]
  · rename_i hR
    subst hloop
    simp [hR]

/-- `Certs::parse` accepts exactly the CERTS bodies `Spec.Link.certs` reads. -/
theorem certs_parse_accepts (body : Slice Std.U8) :
    link.Certs.parse body ⦃ r => (certsView r).isSome = (certs (nats body.val)).isSome ⦄ := by
  apply WP.spec_mono (certs_parse_spec body)
  intro r hr
  rcases hb : nats body.val with _ | ⟨n, rest⟩ <;> rw [hb] at hr <;> simp only at hr
  · subst hr; simp [certsView, certs]
  · simp only [certs, Option.isSome_map]
    cases hR : certsRest n rest with
    | none =>
      rw [hR] at hr
      subst hr
      have : readCerts n rest = none := by simpa [certsRest] using hR
      simp [this, certsView]
    | some R =>
      rw [hR] at hr
      obtain ⟨E, hE, _⟩ := hr
      have : (readCerts n rest).isSome := by simp [certsRest] at hR; obtain ⟨a, h⟩ := hR; simp [h]
      simp [hE, this]

/-! NETINFO -/

/-- The octets after `k` addresses, or `none` when the body ends first. -/
def addrsRest (k : Nat) (b : List Nat) : Option (List Nat) := (readAddrs k b).map Prod.snd

theorem addrsRest_zero (b : List Nat) : addrsRest 0 b = some b := rfl

theorem addrsRest_succ (k : Nat) (b : List Nat) :
    addrsRest (k + 1) b = match readAddr b with
      | some (_, rest) => addrsRest k rest
      | none => none := by
  unfold addrsRest
  simp only [readAddrs]
  cases readAddr b with
  | none => rfl
  | some p =>
    obtain ⟨a, rest⟩ := p
    show Option.map Prod.snd ((readAddrs k rest).bind fun x => some (a :: x.1, x.2)) =
      Option.map Prod.snd (readAddrs k rest)
    cases readAddrs k rest <;> rfl

/-- The address loop: the NETINFO value when the `N - i` addresses left fit, and an error
otherwise. -/
theorem netinfo_loop_spec (iter : core.ops.range.Range Std.U8) (reader : wire.Reader)
    (time_s : Std.U32) (other : link.NetAddress) :
    link.Netinfo.parse_loop iter reader time_s other ⦃ r =>
      match addrsRest (iter.end.val - iter.start.val) (nats reader.rest.val) with
      | some _ => r = .Ok { time_s, other }
      | none => ∃ e, r = .Err e ⦄ := by
  unfold link.Netinfo.parse_loop
  generalize hT : addrsRest (iter.end.val - iter.start.val) (nats reader.rest.val) = T
  apply loop.spec_decr_nat
    (fun (s : core.ops.range.Range Std.U8 × wire.Reader) => s.1.end.val - s.1.start.val)
    (fun s => s.1.end = iter.end ∧ addrsRest (s.1.end.val - s.1.start.val) (nats s.2.rest.val) = T)
  · rintro ⟨it, rd⟩ ⟨he, hI⟩
    unfold link.Netinfo.parse_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_U8_some_spec it hlt as ⟨o, it1, ho, hs1, he1⟩
      subst ho
      simp only
      step with read_address_spec rd as ⟨res, rd1, hres⟩
      have hk : it.end.val - it.start.val = (it.end.val - it1.start.val) + 1 := by omega
      rw [hk, addrsRest_succ] at hI
      cases res with
      | Ok a =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        rw [← hres] at hI
        simp only [he1]
        refine ⟨he, ?_, by omega⟩
        cases a <;> simpa [addrView] using hI
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        rw [← hres] at hI
        simp only [addrView] at hI
        subst hI
        simp
    · step with core.iter.range.IteratorRange.next_U8_none_spec it (by omega) as ⟨o, it1, ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have h0 : it.end.val - it.start.val = 0 := by omega
      rw [h0, addrsRest_zero] at hI
      subst hI
      simp
  · exact ⟨rfl, hT⟩

/-- A NETINFO parse's result as the specification's: `TIME` and `OTHERADDR`, or `none`. -/
def netinfoView : core.result.Result link.Netinfo link.LinkError → Option (Nat × Link.Addr)
  | .Ok n => some (n.time_s.val, netAddrView n.other)
  | .Err _ => none

/-- `Netinfo::parse` reads every NETINFO body as `Spec.Link.netinfo` does. -/
theorem netinfo_parse_spec (body : Slice Std.U8) :
    link.Netinfo.parse body ⦃ r => netinfoView r = netinfo (nats body.val) ⦄ := by
  unfold link.Netinfo.parse
  simp only [wire.Reader.new, u32_eq, bind_ok]
  by_cases h4 : 4 ≤ body.val.length
  swap
  · simp [h4, netinfo, nats, netinfoView, link.LinkError.Insts.CoreConvertFromTruncated.from]
  simp only [h4, ↓reduceDIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have htm : (core.num.U32.from_be_bytes (Array.make 4#usize (List.take 4 body.val)
      (by simp; omega))).val = be (List.take 4 (nats body.val)) := by
    rw [u32_from_be]; simp [nats, List.map_take]
  generalize core.num.U32.from_be_bytes (Array.make 4#usize (List.take 4 body.val) _) = tm at htm ⊢
  have hlen : ¬ (nats body.val).length < 4 := by simp [nats]; omega
  simp only [netinfo, hlen, ↓reduceIte]
  step with read_address_spec as ⟨res, rd2, hres⟩
  simp only [Slice.from_val] at hres
  have hd : nats (body.val.drop 4) = (nats body.val).drop 4 := by simp [nats, List.map_drop]
  rw [hd] at hres
  cases res with
  | Err e =>
    simp only [addrView] at hres
    rw [← hres]
    simp [netinfoView]
  | Ok a =>
    have ha : readAddr ((nats body.val).drop 4) = some (netAddrView a, nats rd2.rest.val) := by
      rw [← hres]; cases a <;> rfl
    rw [ha]
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases h1 : 1 ≤ rd2.rest.val.length
    · obtain ⟨n, l, hnl⟩ := List.exists_cons_of_length_pos (by omega : 0 < rd2.rest.val.length)
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (Pₘ := fun (p : core.result.Result Std.U8 wire.Truncated × wire.Reader) =>
        p.1 = .Ok n ∧ p.2.rest.val = l)
      · rw [u8_eq, dif_pos h1]
        simp [hnl]
      rintro ⟨r2, rd3⟩ ⟨hr2, hrd3⟩
      subst hr2
      simp only [hnl, nats, List.map_cons] at hrd3 ⊢
      simp only [Std.uncurry_apply_pair, WP.uncurry'_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_mono (netinfo_loop_spec _ _ _ _)
      intro r hr
      simp only [hrd3, nats, List.map_cons, Nat.sub_zero] at hr ⊢
      have hz : ((0#u8 : Std.U8)).val = 0 := rfl
      simp only [hz, Nat.sub_zero] at hr
      unfold addrsRest at hr
      cases hra : readAddrs n.val (l.map (fun x => x.val)) with
      | none =>
        rw [hra] at hr
        obtain ⟨e, rfl⟩ := hr
        simp [netinfoView]
      | some q =>
        rw [hra] at hr
        subst hr
        simp [netinfoView, htm]
    · have h0 : rd2.rest.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [u8_eq, h1, h0, nats, netinfoView, link.LinkError.Insts.CoreConvertFromTruncated.from]

/-! VERSIONS -/

/-- One version of the scan: kept when we support it and it beats the best so far. -/
def keep (ours : List Nat) (b : Option Nat) (v : Nat) : Option Nat :=
  if v ∈ ours ∧ b.all (· < v) then some v else b

def omax (b : Option Nat) (v : Nat) : Option Nat := some (b.elim v (max · v))

theorem foldl_omax (a : Nat) (l : List Nat) : l.foldl omax (some a) = some (l.foldl max a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [List.foldl, omax, ih]

theorem foldl_keep (ours l : List Nat) (b : Option Nat) :
    l.foldl (keep ours) b = (l.filter (· ∈ ours)).foldl omax b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl, List.filter]
    by_cases hx : x ∈ ours
    · simp only [hx, decide_true, List.foldl]
      rw [ih]; congr 1
      cases b with
      | none => simp [keep, omax, hx]
      | some c =>
        simp only [keep, omax, hx, true_and, Option.all_some, decide_eq_true_eq, Option.elim]
        by_cases hc : c < x
        · simp [hc]; omega
        · simp [hc]; omega
    · simp only [hx, decide_false, ih]
      congr 1
      simp [keep, hx]

theorem max?_keep (ours l : List Nat) :
    (l.filter (· ∈ ours)).max? = l.foldl (keep ours) none := by
  rw [foldl_keep]
  cases l.filter (· ∈ ours) with
  | nil => rfl
  | cons a t =>
    rw [List.foldl_cons]
    simp only [omax, Option.elim, foldl_omax]
    rfl

theorem versionsOf_append (n : Nat) (l : List Nat) (hl : l.length = 2 * n) (a c : Nat) :
    versionsOf (l ++ [a, c]) = versionsOf l ++ [be [a, c]] := by
  induction n generalizing l with
  | zero => simp at hl; subst hl; simp [versionsOf]
  | succ n ih =>
    match l, hl with
    | x :: y :: rest, hl =>
      simp only [List.cons_append, versionsOf, List.cons.injEq, true_and]
      exact ih rest (by simp at hl; omega)

theorem as_chunks2 (body : Slice Std.U8) :
    ∃ (words : Slice (Std.Array Std.U8 2#usize)) (tail : Slice Std.U8),
      core.slice.Slice.as_chunks 2#usize body = ok (words, tail) ∧
      words.length = body.length / 2 ∧
      (∀ m < words.length, ∀ q < 2, (words.val[m]!).val[q]! = body.val[2 * m + q]!) := by
  unfold core.slice.Slice.as_chunks
  rw [if_neg (by simp)]
  refine ⟨_, _, rfl, by simp, ?_⟩
  intro m hm q hq
  simp at hm
  simp [hm, chunkOf, hq, List.getElem?_drop]

theorem next_some' {T : Type} [Inhabited T] (it : core.slice.iter.Iter T)
    (hi : it.i < it.slice.length) :
    core.slice.iter.IteratorSliceIter.next it =
      ok (some (it.slice.val[it.i]!), { it with i := it.i + 1 }) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_pos (by simpa using hi)]
  simp [Slice.length] at hi
  simp [List.getElem?_eq_getElem hi]
  rfl

theorem next_none' {T : Type} (it : core.slice.iter.Iter T) (hi : ¬ it.i < it.slice.length) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_neg (by simpa using hi)]

def linkVersions : List Nat := [4, 5]

theorem contains_versions (v : Std.U16) :
    core.slice.Slice.contains core.cmp.PartialEqU16 (Array.to_slice link.LINK_VERSIONS) v =
      ok (decide (v.val ∈ linkVersions)) := by
  unfold link.LINK_VERSIONS
  simp only [core.slice.Slice.contains, Array.to_slice, Slice.from_val, Array.make]
  simp only [linkVersions]
  have h4 : v = 4#u16 ↔ v.val = 4 := ⟨fun h => by subst h; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have h5 : v = 5#u16 ↔ v.val = 5 := ⟨fun h => by subst h; rfl, fun h => UScalar.eq_of_val_eq h⟩
  by_cases a4 : v.val = 4
  · simp [h4.mpr a4]; rfl
  · by_cases a5 : v.val = 5
    · simp [h5.mpr a5, a4, h4]
      exact bind_ok false (ok ∘ fun _ => true)
    · simp [a4, a5, h4, h5]; rfl

/-- The version loop: after the chunks before `i`, the best is `keep`'s over their versions. -/
theorem negotiate_loop_spec (body : Slice Std.U8) (words : Slice (Std.Array Std.U8 2#usize))
    (hwl : words.length = body.length / 2)
    (hwv : ∀ m < words.length, ∀ q < 2, (words.val[m]!).val[q]! = body.val[2 * m + q]!)
    (it : core.slice.iter.Iter (Std.Array Std.U8 2#usize)) (hs : it.slice = words)
    (hi : it.i ≤ words.length) (best : Option Std.U16)
    (hb : best.map (·.val) =
      (versionsOf ((nats body.val).take (2 * it.i))).foldl (keep linkVersions) none) :
    link.negotiate_loop it best ⦃ r => r.map (·.val) =
      (versionsOf ((nats body.val).take (2 * words.length))).foldl (keep linkVersions) none ⦄ := by
  unfold link.negotiate_loop
  apply loop.spec_decr_nat
    (fun (s : core.slice.iter.Iter (Std.Array Std.U8 2#usize) × Option Std.U16) =>
      words.length - s.1.i)
    (fun s => s.1.slice = words ∧ s.1.i ≤ words.length ∧ s.2.map (·.val) =
      (versionsOf ((nats body.val).take (2 * s.1.i))).foldl (keep linkVersions) none)
  · rintro ⟨it, b⟩ ⟨hs, hi, hb⟩
    simp only [Std.uncurry_apply_pair] at hs hi hb ⊢
    try dsimp only
    unfold link.negotiate_loop.body
    by_cases hlt : it.i < words.length
    · rw [next_some' it (by rw [hs]; exact hlt)]
      simp only [bind_ok, Std.uncurry_apply_pair, lift, contains_versions]
      have hlen : 2 * it.i + 2 ≤ body.val.length := by
        have : it.i < body.length / 2 := hwl ▸ hlt
        simp [Slice.length] at this; omega
      have hw0 := hwv it.i hlt 0 (by omega)
      have hw1 := hwv it.i hlt 1 (by omega)
      rw [← hs] at hw0 hw1
      generalize it.slice.val[it.i]! = w at hw0 hw1
      have hwl2 : w.val.length = 2 := by simp
      obtain ⟨a, c, hac⟩ : ∃ a c, w.val = [a, c] := by
        match hh : w.val, hwl2 with
        | [a, c], _ => exact ⟨a, c, rfl⟩
      rw [hac] at hw0 hw1
      simp only [List.getElem!_cons_zero, Nat.add_zero, List.getElem!_cons_succ] at hw0 hw1
      rw [getElem!_pos body.val _ (by omega)] at hw0
      rw [getElem!_pos body.val _ (by omega)] at hw1
      have hv : (core.num.U16.from_be_bytes w).val =
          be [(body.val[2 * it.i]).val, (body.val[2 * it.i + 1]).val] := by
        rw [u16_from_be, hac, ← hw0, ← hw1]; rfl
      have htake : (nats body.val).take (2 * (it.i + 1)) = (nats body.val).take (2 * it.i) ++
          [(body.val[2 * it.i]).val, (body.val[2 * it.i + 1]).val] := by
        rw [show 2 * (it.i + 1) = 2 * it.i + 2 by omega, List.take_add]
        congr 1
        apply List.ext_getElem
        · simp [nats]; omega
        · intro k h1 h2
          simp [nats] at h1
          match k, h2 with
          | 0, _ => simp [nats]
          | 1, _ => simp [nats]
      have hnew : versionsOf ((nats body.val).take (2 * (it.i + 1))) =
          versionsOf ((nats body.val).take (2 * it.i)) ++
            [be [(body.val[2 * it.i]).val, (body.val[2 * it.i + 1]).val]] := by
        rw [htake]
        exact versionsOf_append it.i _ (by simp [nats]; omega) _ _
      generalize core.num.U16.from_be_bytes w = v at hv
      have post : ∀ r : Option Std.U16, r.map (·.val) = keep linkVersions (b.map (·.val)) v.val →
          (r.map (·.val) = (versionsOf ((nats body.val).take (2 * (it.i + 1)))).foldl
            (keep linkVersions) none) := by
        intro r hr
        rw [hnew, List.foldl_append, ← hb, hr, hv]
        rfl
      have hmeas : words.length - (it.i + 1) < words.length - it.i := by omega
      by_cases hc : v.val ∈ linkVersions
      · simp only [hc, decide_true, ↓reduceIte]
        cases b with
        | none =>
          simp only [core.option.Option.is_none_or, bind_ok, ↓reduceIte, WP.spec_ok]
          refine ⟨⟨hs, by omega, post _ ?_⟩, hmeas⟩
          simp [keep, hc]
        | some c0 =>
          simp only [core.option.Option.is_none_or,
            link.negotiate.closure.Insts.CoreOpsFunctionFnOnceTupleU16Bool,
            link.negotiate.closure.Insts.CoreOpsFunctionFnOnceTupleU16Bool.call_once, bind_ok]
          by_cases hgt : c0.val < v.val
          · have : c0 < v := by scalar_tac
            simp only [gt_iff_lt, this, decide_true, ↓reduceIte, WP.spec_ok]
            refine ⟨⟨hs, by omega, post _ ?_⟩, hmeas⟩
            simp [keep, hc, hgt]
          · have : ¬ c0 < v := by scalar_tac
            simp only [gt_iff_lt, this, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            refine ⟨⟨hs, by omega, post _ ?_⟩, hmeas⟩
            simp [keep, hc, hgt]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨⟨hs, by omega, post _ ?_⟩, hmeas⟩
        simp [keep, hc]
    · rw [next_none' it (by rw [hs]; exact hlt)]
      simp only [bind_ok, Std.uncurry_apply_pair, WP.spec_ok]
      have : it.i = words.length := by omega
      rw [← this]; exact hb
  · exact ⟨hs, hi, hb⟩

/-- A VERSIONS negotiation's result as the specification's; `none` for an error it has no name
for. -/
def negView : core.result.Result Std.U16 link.LinkError → Option (Except VersionsError Nat)
  | .Ok v => some (.ok v.val)
  | .Err .VersionsOddLength => some (.error .oddLength)
  | .Err .NoCommonVersion => some (.error .noCommon)
  | .Err _ => none

/-- `negotiate` gives every VERSIONS body the link protocol `Spec.Link.negotiate` gives a client
that supports `LINK_VERSIONS` (4 and 5): the highest version both list, `VersionsOddLength`
for an odd body and `NoCommonVersion` when no version is shared. -/
theorem negotiate_spec (body : Slice Std.U8) :
    link.negotiate body ⦃ r => negView r = some (negotiate linkVersions (nats body.val)) ⦄ := by
  unfold link.negotiate
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok, Slice.len]
  have hl : (nats body.val).length = body.val.length := by simp [nats]
  by_cases hev : body.val.length % 2 = 0
  · rw [if_pos (by simp; omega)]
    obtain ⟨words, tail, hc, hwl, hwv⟩ := as_chunks2 body
    rw [hc]
    simp only [bind_ok, Std.uncurry_apply_pair,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    apply WP.spec_bind (negotiate_loop_spec body words hwl hwv ⟨words, 0⟩ rfl (by simp) none
      (by simp [versionsOf]))
    intro best hbest
    have htk : (nats body.val).take (2 * words.length) = nats body.val := by
      rw [hwl]; apply List.take_of_length_le; simp [Slice.length, nats]; omega
    rw [htk, ← max?_keep] at hbest
    simp only [negotiate, hl, hev, ne_eq, not_true_eq_false, ↓reduceIte]
    cases best with
    | none =>
      simp only [Option.map_none] at hbest
      rw [← hbest]
      simp [core.option.Option.ok_or, negView]
    | some v =>
      simp only [Option.map_some] at hbest
      rw [← hbest]
      simp [core.option.Option.ok_or, negView]
  · rw [if_neg (by simp; omega)]
    simp [negotiate, hl, hev, negView]

end AnonRpcTor.Proofs.LinkParse
