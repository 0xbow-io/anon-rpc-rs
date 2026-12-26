import TlsClient.Proofs.Hello12
import TlsClient.Proofs.Back

/-!
# The dual client's TLS 1.2 offer

`suites_12` keeps at most six codes, each a TLS 1.2 suite the client implements, and
`Offer12::new` keeps them as its suites. So the offer a dual client's `start` builds meets
`server_hello_spec`'s hypotheses.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Offer12P

open TlsClient.CodecP
open TlsClient.Hello12P

/-- An offer `server_hello_spec` accepts: at most six suites, each one the client implements. -/
def Offer12Ok (offer : tls12.handshake.Offer12) : Prop :=
  offer.n_suites.val ≤ 6 ∧ ∀ c ∈ suitesOf offer, c ∈ codes12

/-- The specification's view of an offer and the client's ALPN list. -/
def specOffer (offer : tls12.handshake.Offer12) (alpn : Slice (Slice Std.U8)) :
    Tls.Spec.Tls12.Offer :=
  { cipherSuites := suitesOf offer, serverName := offer.server_name,
    statusRequest := offer.status_request, alpn := offeredOf alpn }

theorem set_opt_none {T : Type} (l : List T) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => rfl
  | cons x tl ih =>
    unfold List.set_opt
    split
    · rfl
    · rw [ih]

theorem get_mut_none_spec {T : Type} (s : Slice T) (i : Std.Usize) (h : s.length ≤ i.val) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ o back =>
      o = none ∧ (back none).val = s.val ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, WP.spec_ok]
  refine ⟨?_, ?_⟩
  · rw [Slice.getElem?_Usize_eq]; exact List.getElem?_eq_none h
  · rw [Slice.set_opt_val_eq, set_opt_none]

theorem code_mem (s : tls12.CipherSuite12) :
    tls12.CipherSuite12.code s ⦃ c => c.val ∈ codes12 ⦄ := by
  cases s <;> simp [tls12.CipherSuite12.code, codes12]

/-- `offers_aead` returns. -/
theorem offers_aead_ok (suites : Slice suite.CipherSuite) (s : tls12.CipherSuite12) :
    versions.dual.offers_aead suites s ⦃ _ => True ⦄ := by
  unfold versions.dual.offers_aead versions.dual.offers_aead_loop
  apply loop.spec_decr_nat (fun (y : Bool × Std.Usize) => suites.length - y.2.val)
    (fun y => y.2.val ≤ suites.length)
  · rintro ⟨found, i⟩ hi
    simp only at hi ⊢
    unfold versions.dual.offers_aead_loop.body
    dsimp only
    split
    case isTrue hlt =>
      have hlt' : i.val < suites.length := by simpa using hlt
      step with PrfP.get_usize_spec suites i hlt' as ⟨o, ho⟩
      subst ho
      simp only
      apply WP.spec_bind (Pₘ := fun _ => True)
      · generalize suites.val[i.val] = t
        cases t <;> cases s <;>
          simp [suite.CipherSuite.aead, tls12.CipherSuite12.aead,
            suite.Aead.Insts.CoreCmpPartialEqAead.eq] <;> split <;> simp
      · intro _ _
        step as ⟨i2, hi2⟩
        exact ⟨by omega, by omega⟩
    case isFalse => simp
  · simp

theorem suites_12_spec (suites : Slice suite.CipherSuite) :
    versions.dual.suites_12 suites ⦃ r =>
      r.2.val ≤ 6 ∧ ∀ c ∈ (r.1.val.take r.2.val).map (·.val), c ∈ codes12 ⦄ := by
  unfold versions.dual.suites_12 versions.dual.suites_12_loop
  have hmax : tls12.handshake.MAX_SUITES_12.val = 6 := by
    unfold tls12.handshake.MAX_SUITES_12; simp [tls12.CipherSuite12.ALL, Array.to_slice]
  apply loop.spec_decr_nat
    (fun (y : Array Std.U16 6#usize × Std.Usize × Std.Usize) => 6 - y.2.2.val)
    (fun y => y.2.2.val ≤ 6 ∧ y.2.1.val ≤ 6 ∧
      ∀ c ∈ (y.1.val.take y.2.1.val).map (·.val), c ∈ codes12)
  · rintro ⟨out, n, i⟩ ⟨hi, hn, hc⟩
    simp only at hi hn hc ⊢
    unfold versions.dual.suites_12_loop.body
    split
    case isTrue hlt =>
      have hlt' : i.val < 6 := by rw [← hmax]; simpa using hlt
      have hol : out.val.length = 6 := by simp
      simp only [lift, bind_ok]
      step with PrfP.get_usize_spec (Array.to_slice tls12.CipherSuite12.ALL) i
        (by simp [Array.to_slice, Slice.length, tls12.CipherSuite12.ALL]; omega) as ⟨o, ho⟩
      subst ho
      simp only
      apply WP.spec_bind (Pₘ := fun (q : Array Std.U16 6#usize × Std.Usize) => q.2.val ≤ 6 ∧
        ∀ c ∈ (q.1.val.take q.2.val).map (·.val), c ∈ codes12)
      · apply WP.spec_bind (offers_aead_ok suites _)
        intro b _
        split
        · rcases hsm : Array.to_slice_mut out with ⟨s2, tback⟩
          simp only [Array.to_slice_mut, Prod.mk.injEq] at hsm
          obtain ⟨hs2', htback⟩ := hsm
          have hs2 : s2.val = out.val := by rw [← hs2']; simp [Array.to_slice]
          subst htback
          by_cases hn6 : n.val < 6
          · step with PrfP.get_mut_usize_spec s2 n
              (by simp [Slice.length, hs2]; omega) as ⟨o1, back, ho1, hback⟩
            subst ho1
            simp only
            step with code_mem as ⟨slot, hslot⟩
            step as ⟨n2, hn2⟩
            have hset : (Array.from_slice out (back (some slot))).val = out.val.set n.val slot := by
              rw [Array.from_slice_val _ _ (by rw [hback]; simp [hs2]), hback, hs2]
            refine ⟨by omega, ?_⟩
            rw [hset, hn2, take_set_succ _ _ _ (by omega)]
            intro c hc'
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton] at hc'
            rcases hc' with hc' | rfl
            · exact hc c hc'
            · exact hslot
          · step with get_mut_none_spec s2 n (by simp [Slice.length, hs2]; omega)
              as ⟨o1, back, ho1, hb⟩
            subst ho1
            simp only [WP.spec_ok]
            have hset : (Array.from_slice out (back none)).val = out.val := by
              rw [Array.from_slice_val _ _ (by simp [hb, hs2]), hb, hs2]
            exact ⟨hn, by rw [hset]; exact hc⟩
        · simp only [WP.spec_ok]; exact ⟨hn, hc⟩
      · rintro ⟨out1, n1⟩ ⟨hn1, hc1⟩
        step as ⟨i1, hi1⟩
        exact ⟨by omega, hn1, hc1, by omega⟩
    case isFalse =>
      simp only [WP.spec_ok]
      exact ⟨hn, hc⟩
  · exact ⟨by simp, by simp, by simp⟩

/-- `Offer12::new` keeps the suites it is given. -/
theorem offer_new_spec (cr : Array Std.U8 32#usize) (suites groups : Slice Std.U16)
    (schemes : tls12.handshake.Schemes) (hs : suites.length ≤ 6) (hg : groups.length ≤ 3) :
    tls12.handshake.Offer12.new cr suites groups schemes ⦃ o =>
      o.n_suites.val = suites.length ∧ o.suites.val.take o.n_suites.val = suites.val ∧
      o.server_name = false ∧ o.status_request = false ∧ o.client_random = cr ⦄ := by
  unfold tls12.handshake.Offer12.new
  have h6 : tls12.handshake.MAX_SUITES_12.val = 6 := by
    unfold tls12.handshake.MAX_SUITES_12; simp [tls12.CipherSuite12.ALL, Array.to_slice]
  have h3 : tls12.handshake.MAX_GROUPS_12.val = 3 := by
    unfold tls12.handshake.MAX_GROUPS_12; simp
  step
  step
  step with Array.to_slice_mut_spec as ⟨s, back, hs', hback⟩
  step with PrfP.copy_prefix_spec _ s suites as ⟨k, s1, hk, hs1⟩
  step with Array.to_slice_mut_spec as ⟨s2, back2, hs2, hback2⟩
  step with PrfP.copy_prefix_spec _ s2 groups as ⟨k2, s3, hk2, hs3⟩
  have hsl : s.length = 6 := by simp [Slice.length, hs']
  have hk' : k.val = suites.length := by rw [hk, hsl]; omega
  refine ⟨by simp [Slice.length], ?_⟩
  rw [hback, Array.from_slice_val _ _ (by
    simp only [hs1, List.length_append, List.length_take, List.length_drop]
    simp only [Slice.length] at hsl hk' ⊢; simp [hs'] at hsl ⊢; omega)]
  rw [hs1, hk']
  simp only [Slice.len_val]
  rw [List.take_append_of_le_length (by simp [Slice.length]),
    List.take_of_length_le (by simp [Slice.length])]
  simp [Slice.length]


theorem spec_of_ok {α : Type} {m : Result α} {Q : α → Prop} {a : α} (hs : m ⦃ Q ⦄)
    (h : m = ok a) : Q a := by
  obtain ⟨b, hb, hq⟩ := ChecksP.ok_of_spec hs
  rw [hb] at h
  simp only [ok.injEq] at h
  subst h
  exact hq

theorem prefix_of_get {T : Type} {N : Std.Usize} (a : Std.Array T N) (n : Std.Usize)
    {t : Slice T}
    (h : (do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T)
        (Array.to_slice a) { «end» := n }
      core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault T) o) = ok t) :
    t.length ≤ N.val ∧ (n.val ≤ N.val → t.val = a.val.take n.val) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get] at h
  split at h
  · rename_i hle
    simp only [bind_ok, core.option.Option.unwrap_or_default, ok.injEq] at h
    subst h
    simp [Slice.length, List.slice, Array.to_slice]
  · rename_i hgt
    simp only [bind_ok, core.option.Option.unwrap_or_default,
      Shared0Slice.Insts.CoreDefaultDefault.default, ok.injEq] at h
    subst h
    refine ⟨by simp [Slice.new, Slice.length, Slice.val]; first | exact Nat.zero_le _ | simp [Data.ListN.ListN.toList] | (unfold Data.ListN.ListN.toList; simp), fun hn => absurd ?_ hgt⟩
    simp [Array.to_slice]; omega


theorem prefix_of_get2 {T : Type} {N : Std.Usize} (a : Std.Array T N) (n : Std.Usize)
    {o : Option (Slice T)} {t : Slice T}
    (ho : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T)
      (Array.to_slice a) { «end» := n } = ok o)
    (ht : core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault T) o = ok t) :
    t.length ≤ N.val ∧ (n.val ≤ N.val → t.val = a.val.take n.val) :=
  prefix_of_get a n (by rw [ho, bind_ok, ht])

section Hello

open TlsClient.ScheduleP (HashLaw)

variable {P H K E D : Type} {inst : prf.PrfProvider P H K E D} {p : P}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

/-- `server_hello` on an offer `Offer12Ok` holds for: RFC 5246 section 7.4.1.3's ServerHello,
checked against the offer the client sent. -/
theorem server_hello_offer (hlaw : HashLaw inst.providerProviderInst p Abs)
    {offer : tls12.handshake.Offer12} (hok : Offer12Ok offer) (alpn : Slice (Slice Std.U8))
    (ch msg : Slice Std.U8) (hlen : ch.length + msg.length < 2 ^ 64) :
    tls12.handshake.server_hello inst p offer alpn ch msg ⦃ r =>
      HelloOut Abs alpn offer ch msg r
        (Tls.Spec.Tls12.onServerHello (specOffer offer alpn) (bs msg.val)) ⦄ :=
  server_hello_spec hlaw offer alpn ch msg _ rfl hok.1 hok.2 rfl rfl rfl hlen

end Hello

section Start

variable {P V H K E D H' K' E' D' : Type} (inst : provider.Provider P H K E D)
  (vinst : verify.Authenticator V P H' K' E' D')

/-- The TLS 1.2 offer a dual client's first flight makes meets `server_hello_spec`'s
hypotheses. -/
theorem start_offer {env : handshake.Env P V} {cached : Option group.NamedGroup}
    {hl : versions.dual.Hello P H K E D}
    (h : versions.dual.start inst vinst env cached = ok (.Ok hl)) : Offer12Ok hl.offer_12 := by
  unfold versions.dual.start at h
  obtain ⟨b, -, h⟩ := EncodeP.bind_ok_run h
  obtain ⟨u, -, h⟩ := EncodeP.bind_ok_run h
  obtain ⟨⟨su, ns⟩, hsu, h⟩ := EncodeP.bind_ok_run h
  try simp only [uncurry_apply_pair] at h
  have hsc := spec_of_ok (suites_12_spec env.config.cipher_suites) hsu
  simp only at hsc
  obtain ⟨⟨gr, ng⟩, -, h⟩ := EncodeP.bind_ok_run h
  try simp only [uncurry_apply_pair] at h
  split_ifs at h with h0 h1
  · simp at h
  · simp at h
  try simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := EncodeP.bind_ok_run h
  obtain ⟨s1, hs1, h⟩ := EncodeP.bind_ok_run h
  have hpre := prefix_of_get2 su ns ho hs1
  obtain ⟨r, -, h⟩ := EncodeP.bind_ok_run h
  cases r with
  | Err e => simp [MessageP.branch_err, MessageP.residual_err] at h
  | Ok val =>
  simp only [MessageP.branch_ok, bind_ok] at h
  obtain ⟨⟨en, n⟩, -, h⟩ := EncodeP.bind_ok_run h
  try simp only [uncurry_apply_pair] at h
  try simp only [lift, bind_ok] at h
  obtain ⟨o1, -, h⟩ := EncodeP.bind_ok_run h
  obtain ⟨s2, -, h⟩ := EncodeP.bind_ok_run h
  obtain ⟨⟨r1, offer⟩, -, h⟩ := EncodeP.bind_ok_run h
  try simp only [uncurry_apply_pair] at h
  cases r1 with
  | Err e => simp [MessageP.branch_err, MessageP.residual_err] at h
  | Ok val1 =>
  simp only [MessageP.branch_ok, bind_ok] at h
  obtain ⟨⟨r2, out⟩, -, h⟩ := EncodeP.bind_ok_run h
  try simp only [uncurry_apply_pair] at h
  cases r2 with
  | Err e => simp [MessageP.branch_err, MessageP.residual_err] at h
  | Ok u2 =>
  simp only [MessageP.branch_ok, bind_ok] at h
  try simp only [lift, bind_ok] at h
  obtain ⟨o2, ho2, h⟩ := EncodeP.bind_ok_run h
  obtain ⟨g1, hg1, h⟩ := EncodeP.bind_ok_run h
  have hgp := prefix_of_get2 gr ng ho2 hg1
  obtain ⟨o12, ho12, h⟩ := EncodeP.bind_ok_run h
  have hof := spec_of_ok (offer_new_spec offer.random s1 g1 _ (by simpa using hpre.1)
    (by simpa using hgp.1)) ho12
  obtain ⟨_, -, h⟩ := EncodeP.bind_ok_run h
  obtain ⟨_, -, h⟩ := EncodeP.bind_ok_run h
  simp only [ok.injEq, core.result.Result.Ok.injEq] at h
  subst h
  obtain ⟨hn, hsv, -⟩ := hof
  have hns : ns.val ≤ 6 := hsc.1
  have hs1v : s1.val = su.val.take ns.val := hpre.2 (by simpa using hns)
  refine ⟨by rw [hn]; simpa [Slice.length, hs1v] using hns, ?_⟩
  unfold suitesOf
  simp only
  rw [hsv, hs1v]
  exact hsc.2

end Start

end TlsClient.Offer12P
