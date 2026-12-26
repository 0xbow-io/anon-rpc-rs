import TlsClient.Proofs.LinkHello
import TlsClient.Proofs.DualDecide

/-!
# The link client's offer and first flight

`link::decide` and `link::retried` record the TLS 1.3 offer `offered` gives: the three TLS 1.3
suites, the three groups, one X25519 share and the seven extension types of `OFFERED_13`.
`linkView` is the ClientHello whose offer that is, the 1.3 view the TLS 1.3 code checks the
server's messages against; the hello the client sends is `linkHelloOf` at `linkOrder`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP

variable {P V H K E D Pk : Type}

/-- What `offer_data` makes of `offered`'s offer. -/
structure LinkOffer (od : handshake.OfferData) (random session_id : Array Std.U8 32#usize)
    (g : Std.U16) : Prop where
  random : od.random = random
  sid : od.session_id = session_id
  suites : od.suites.val = link.hello.SUITES_13.val
  n_suites : od.n_suites.val = 3
  groups : od.groups.val.take 3 = link.hello.GROUPS.val
  n_groups : od.n_groups.val = 3
  shares : od.share_groups.val.take 1 = [g]
  n_shares : od.n_shares.val = 1
  ext : od.extensions.val = link.OFFERED_13.val
  n_ext : od.n_extensions.val = 7

theorem copy_into_spec (f t : Slice Std.U16) (h : f.length ≤ t.length) :
    handshake.resume.copy_into f t ⦃ n t' => n.val = f.length ∧
      t'.val = f.val ++ t.val.drop f.length ⦄ := by
  unfold handshake.resume.copy_into
  have : Slice.len f ≤ Slice.len t := by
    have h1 : (Slice.len f).val = f.length := by simp [Slice.len_val]
    have h2 : (Slice.len t).val = t.length := by simp [Slice.len_val]
    scalar_tac
  simp only [massert, this, decide_true, ↓reduceIte, bind_ok]
  apply WP.spec_mono (PrfP.copy_prefix_spec _ t f)
  rintro ⟨n, t'⟩ ⟨hn, ht⟩
  have hn' : n.val = f.length := by rw [hn]; exact Nat.min_eq_left h
  refine ⟨hn', ?_⟩
  rw [ht, hn', List.take_of_length_le (by simp [Slice.length])]

/-- `decide`'s offer. -/
theorem link_offer_spec (random session_id : Array Std.U8 32#usize) :
    (do
      let i ← group.NamedGroup.code group.NamedGroup.X25519
      let s ← lift (Array.to_slice (Array.make 1#usize [i]))
      let o ← link.offered random session_id s
      handshake.resume.offer_data o) ⦃ od => LinkOffer od random session_id 29#u16 ⦄ := by
  simp only [group.NamedGroup.code, lift, bind_ok, link.offered]
  unfold handshake.resume.offer_data
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
  apply WP.spec_bind (copy_into_spec _ _ (by simp [Slice.length, Array.to_slice, link.hello.SUITES_13]))
  rintro ⟨i, s1⟩ ⟨hi, hs1⟩
  apply WP.spec_bind (copy_into_spec _ _ (by simp [Slice.length, Array.to_slice, link.hello.GROUPS]))
  rintro ⟨i1, s3⟩ ⟨hi1, hs3⟩
  apply WP.spec_bind (copy_into_spec _ _ (by simp [Slice.length, Array.to_slice, Array.make]))
  rintro ⟨i2, s5⟩ ⟨hi2, hs5⟩
  apply WP.spec_bind (copy_into_spec _ _ (by simp [Slice.length, Array.to_slice, link.OFFERED_13]))
  rintro ⟨i3, s7⟩ ⟨hi3, hs7⟩
  simp only [uncurry_apply_pair, WP.spec_ok]
  simp only [Array.val_to_slice, Slice.length] at hi hs1 hi1 hs3 hi2 hs5 hi3 hs7
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Array.from_slice_val _ _ (by rw [hs1]; simp [link.hello.SUITES_13]), hs1]
    simp [link.hello.SUITES_13]
  · rw [hi]; simp [link.hello.SUITES_13]
  · rw [Array.from_slice_val _ _ (by rw [hs3]; simp [link.hello.GROUPS]), hs3]
    simp [link.hello.GROUPS]
  · rw [hi1]; simp [link.hello.GROUPS]
  · rw [Array.from_slice_val _ _ (by rw [hs5]; simp [Array.make]), hs5]
    simp [Array.make]
  · rw [hi2]; simp [Array.make]
  · rw [Array.from_slice_val _ _ (by rw [hs7]; simp [link.OFFERED_13]), hs7]
    simp [link.OFFERED_13]
  · rw [hi3]; simp [link.OFFERED_13]

theorem LinkOffer.bounds {od : handshake.OfferData} {r s : Array Std.U8 32#usize} {g : Std.U16}
    (h : LinkOffer od r s g) : OfferOk od :=
  ⟨by rw [h.n_suites]; decide, by rw [h.n_groups]; decide, by rw [h.n_shares]; decide⟩

/-- The 1.3 view of a link hello: the ClientHello whose offer `offered` records, the TLS 1.3
suites and `OFFERED_13`'s extensions in its order. -/
def linkView (lh : link.hello.LinkHello) : Tls.Spec.ClientHello :=
  { random := bs lh.random.val
    legacySessionId := bs lh.session_id.val
    cipherSuites := link.hello.SUITES_13.val.map (·.val)
    legacyCompressionMethods := Tls.Spec.u8 0
    extensions := [linkValOf lh 0, .supportedVersionsClient [0x0304], linkValOf lh 10,
      linkValOf lh 51, linkValOf lh 13, linkValOf lh 45, linkValOf lh 5] }

theorem view_offer (lh : link.hello.LinkHello) :
    Tls.Spec.Offer.ofClientHello (linkView lh) =
      { legacySessionId := bs lh.session_id.val
        cipherSuites := [0x1302, 0x1301, 0x1303]
        versions := [0x0304]
        supportedGroups := [29, 23, 24]
        keyShareGroups := [lh.share_group.val]
        pskCount := 0
        pskModes := []
        extensionTypes := [0, 43, 10, 51, 13, 45, 5] } := by
  simp [Tls.Spec.Offer.ofClientHello, linkView, linkValOf, Tls.Spec.findExtension,
    Tls.Spec.ExtensionValue.type, Tls.Spec.ExtensionType.serverName,
    Tls.Spec.ExtensionType.supportedVersions, Tls.Spec.ExtensionType.supportedGroups,
    Tls.Spec.ExtensionType.keyShare, Tls.Spec.ExtensionType.preSharedKey,
    Tls.Spec.ExtensionType.pskKeyExchangeModes, Tls.Spec.ExtensionType.signatureAlgorithms,
    link.hello.SUITES_13, link.hello.GROUPS, Array.make]

/-- The offer `offer_data` records is the 1.3 view's, for a hello of X25519. -/
theorem LinkOffer.rep {od : handshake.OfferData} {lh : link.hello.LinkHello} {g : Std.U16}
    (h : LinkOffer od lh.random lh.session_id g) (hg : lh.share_group = g) :
    ∃ c, handshake.OfferData.offer od = ok c ∧
      offerOf c = Tls.Spec.Offer.ofClientHello (linkView lh) := by
  apply ChecksP.ok_of_spec
  rw [view_offer, hg]
  have a1 := h.n_suites
  have a2 := h.n_groups
  have a3 := h.n_shares
  have a4 := h.n_ext
  unfold handshake.OfferData.offer
  simp only [lift, bind_ok]
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  unfold offerOf nats
  simp only [hs1, hs2, hs3, hs4, List.slice, h.suites, h.n_suites, h.groups, h.n_groups, h.shares,
    h.n_shares, h.ext, h.n_ext, h.sid]
  simp only [messages.TLS13, Std.Array.empty, Array.make, Array.val_to_slice, List.slice,
    List.drop_zero, Nat.sub_zero, a1, a2, a3, a4]
  simp only [← List.map_take, h.groups, h.shares, h.suites, h.ext]
  simp [link.hello.SUITES_13, link.hello.GROUPS, link.OFFERED_13, Array.make,
    messages.extension_type.SERVER_NAME, messages.extension_type.SUPPORTED_VERSIONS,
    messages.extension_type.SUPPORTED_GROUPS, messages.extension_type.KEY_SHARE,
    messages.extension_type.SIGNATURE_ALGORITHMS, messages.extension_type.PSK_KEY_EXCHANGE_MODES,
    messages.extension_type.STATUS_REQUEST]

theorem linkOrder_perm (seed : Std.U16) (cookie : Bool) :
    ((linkOrder seed cookie).map (·.val)).Perm (linkBase cookie) := by
  obtain ⟨r, hr, h1⟩ := ChecksP.ok_of_spec (extension_order_eq seed cookie)
  obtain ⟨r', hr', -, h2⟩ := ChecksP.ok_of_spec (extension_order_spec seed cookie)
  rw [hr] at hr'
  simp only [Result.ok.injEq] at hr'
  subst hr'
  rw [← h1]; exact h2

theorem linkValOf_type (lh : link.hello.LinkHello) (t : Nat) : (linkValOf lh t).type = t := by
  unfold linkValOf
  split_ifs <;> subst_vars <;> rfl

theorem find_link (lh : link.hello.LinkHello) (T : Nat) (ord : List Std.U16) :
    Tls.Spec.findExtension T (ord.map fun t => linkValOf lh t.val) =
      if T ∈ ord.map (·.val) then some (linkValOf lh T) else none := by
  unfold Tls.Spec.findExtension
  induction ord with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.find?_cons, linkValOf_type, List.mem_cons]
    by_cases ha : a.val = T
    · subst ha; simp
    · simp only [ha, decide_false, ih]
      by_cases hT : T ∈ l.map (·.val)
      · simp [hT]
      · simp [hT, Ne.symm ha]

/-- The offer of the hello the link client sends, at an order of `linkBase`'s types. -/
theorem link_offer {lh : link.hello.LinkHello} {ord : List Std.U16} {c : Bool}
    (hp : (ord.map (·.val)).Perm (linkBase c)) :
    Tls.Spec.Offer.ofClientHello (linkHelloOf lh ord) =
      { legacySessionId := bs lh.session_id.val
        cipherSuites := link.hello.SUITES_13.val.map (·.val) ++ link.hello.SUITES_12.val.map (·.val) ++
          [0x00ff]
        versions := [0x0304, 0x0303]
        supportedGroups := [29, 23, 24]
        keyShareGroups := [lh.share_group.val]
        pskCount := 0
        pskModes := []
        extensionTypes := ord.map (·.val) } := by
  have m : ∀ t, t ∈ ord.map (·.val) ↔ t ∈ linkBase c := fun t => hp.mem_iff
  unfold Tls.Spec.Offer.ofClientHello linkHelloOf
  simp only [find_link, Tls.Spec.ExtensionType.supportedVersions, Tls.Spec.ExtensionType.supportedGroups,
    Tls.Spec.ExtensionType.keyShare, Tls.Spec.ExtensionType.preSharedKey,
    Tls.Spec.ExtensionType.pskKeyExchangeModes, m, List.map_map]
  have e : ((fun e : Tls.Spec.ExtensionValue => e.type) ∘ fun t : Std.U16 => linkValOf lh t.val) =
      fun t => t.val := by funext t; exact linkValOf_type lh t.val
  rw [e]
  cases c <;> simp [linkBase, linkTypes, linkValOf, link.hello.GROUPS, Array.make]

/-- The extension types the link hello has and its 1.3 view lacks: `ec_point_formats`,
`extended_master_secret` and, after a HelloRetryRequest, `cookie`. -/
abbrev L13 (t : Nat) : Prop := t = 11 ∨ t = 23 ∨ t = 44

/-- The link hello's offer is its 1.3 view's with TLS 1.2 added. -/
theorem link_sim (lh : link.hello.LinkHello) {ord : List Std.U16} {c : Bool}
    (hp : (ord.map (·.val)).Perm (linkBase c)) :
    OfferSimX L13 (Tls.Spec.Offer.ofClientHello (linkView lh))
      (Tls.Spec.Offer.ofClientHello (linkHelloOf lh ord)) := by
  have m : ∀ t, t ∈ ord.map (·.val) ↔ t ∈ linkBase c := fun t => hp.mem_iff
  rw [view_offer, link_offer hp]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro x hx
    simp [link.hello.SUITES_13, link.hello.SUITES_12, Array.make] at hx ⊢
    omega
  · intro x hx hn
    simp [link.hello.SUITES_13, link.hello.SUITES_12, Array.make] at hx hn
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega
  · intro v hv
    simp only [Tls.Spec.tls13] at hv
    simp; omega
  · intro t ht
    rw [m]
    simp at ht
    cases c <;> simp [linkBase, linkTypes] <;> omega
  · intro t ht hn
    rw [m] at ht
    simp at hn
    cases c <;> simp [linkBase, linkTypes] at ht <;> unfold L13 <;> omega

/-! ## The second hello -/

/-- Where the link client's sort puts the cookie. -/
def linkCookieAt (seed : Std.U16) : Nat := (linkOrder seed true).idxOf messages.extension_type.COOKIE

theorem cookie_not_base (seed : Std.U16) :
    messages.extension_type.COOKIE ∉ linkOrder seed false := by
  intro h
  have hm : messages.extension_type.COOKIE.val ∈ (linkOrder seed false).map (·.val) :=
    List.mem_map_of_mem h
  rw [(linkOrder_perm seed false).mem_iff] at hm
  simp [linkBase, linkTypes, messages.extension_type.COOKIE] at hm

theorem linkOrder_at (seed : Std.U16) :
    linkOrder seed true = (linkOrder seed false).take (linkCookieAt seed) ++
      messages.extension_type.COOKIE :: (linkOrder seed false).drop (linkCookieAt seed) := by
  obtain ⟨k, hk, he⟩ := linkOrder_cookie seed
  have hn := cookie_not_base seed
  have hi : linkCookieAt seed = k := by
    unfold linkCookieAt
    rw [he, List.idxOf_append_of_notMem (fun h => hn (List.mem_of_mem_take h))]
    simp [List.length_take, Nat.min_eq_left hk]
  rw [hi]; exact he

/-- The key share a retry sends, at the slot of a link hello's types. -/
def sharedVal (lh : link.hello.LinkHello) (share : Option Tls.Spec.KeyShareEntry)
    (v : Tls.Spec.ExtensionValue) : Tls.Spec.ExtensionValue :=
  match share with
  | none => v
  | some e => match v with
    | .keyShareClient _ => .keyShareClient [e]
    | v => v

theorem val_51 (h : link.hello.LinkHello) :
    linkValOf h 51 = .keyShareClient [⟨h.share_group.val, bs h.share.val⟩] := by
  simp only [linkValOf]; rfl

theorem not_share (h : link.hello.LinkHello) {t : Nat} (h51 : t ≠ 51) {e : Tls.Spec.KeyShareEntry} :
    (match linkValOf h t with
      | .keyShareClient _ => Tls.Spec.ExtensionValue.keyShareClient [e]
      | v => v) = linkValOf h t := by
  unfold linkValOf
  split_ifs <;> first | rfl | (exfalso; omega)

theorem val_same {lh lh2 : link.hello.LinkHello} (hn : lh2.server_name.val = lh.server_name.val)
    {t : Nat} (h44 : t ≠ 44) (h51 : t ≠ 51) : linkValOf lh t = linkValOf lh2 t := by
  unfold linkValOf
  rw [hn]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `retryHello`'s extensions before the cookie. -/
def shareExt (share : Option Tls.Spec.KeyShareEntry) (l : List Tls.Spec.ExtensionValue) :
    List Tls.Spec.ExtensionValue :=
  match share with
  | none => l
  | some e => l.map fun
    | .keyShareClient _ => .keyShareClient [e]
    | v => v

theorem retry_shared (first : Tls.Spec.ClientHello) (r : Tls.Spec.RetryRequest)
    (share : Option Tls.Spec.KeyShareEntry) (k : Nat) :
    Tls.Spec.retryHello first r share (some k) =
      { first with extensions := match r.cookie with
        | none => shareExt share first.extensions
        | some c => (shareExt share first.extensions).take k ++ .cookie c ::
            (shareExt share first.extensions).drop k } := by
  unfold Tls.Spec.retryHello shareExt
  cases r.cookie <;> cases share <;> rfl

/-- Section 4.1.2's second ClientHello of the link client is the specification's `retryHello` of
the first, with the cookie at the sort's place. -/
theorem retry_link {lh lh2 : link.hello.LinkHello} (seed : Std.U16) (r : Tls.Spec.RetryRequest)
    (share : Option Tls.Spec.KeyShareEntry)
    (hr : lh2.random = lh.random) (hs : lh2.session_id = lh.session_id)
    (hn : lh2.server_name.val = lh.server_name.val) (hc0 : lh.cookie = none)
    (hsh : match share with
      | none => lh2.share_group = lh.share_group ∧ lh2.share.val = lh.share.val
      | some e => e = ⟨lh2.share_group.val, bs lh2.share.val⟩)
    (hck : r.cookie = lh2.cookie.map fun c => bs c.val) :
    Tls.Spec.retryHello (linkHelloOf lh (linkOrder seed false)) r share (some (linkCookieAt seed)) =
      linkHelloOf lh2 (linkOrder seed lh2.cookie.isSome) := by
  have h44 : ∀ t ∈ linkOrder seed false, t.val ≠ 44 := by
    intro t ht h; apply cookie_not_base seed
    have : t = messages.extension_type.COOKIE := by
      apply UScalar.eq_of_val_eq; simp [messages.extension_type.COOKIE, h]
    rw [← this]; exact ht
  -- The extensions before the cookie goes in.
  have hmap : shareExt share (linkHelloOf lh (linkOrder seed false)).extensions =
      (linkOrder seed false).map fun t => linkValOf lh2 t.val := by
    unfold linkHelloOf shareExt
    cases share with
    | none =>
      obtain ⟨hg, hsv⟩ := hsh
      dsimp only
      refine List.map_congr_left (fun t ht => ?_)
      unfold linkValOf
      simp only [hn, hg, hsv, if_neg (h44 t ht)]
    | some e =>
      dsimp only at hsh ⊢
      subst hsh
      rw [List.map_map]
      refine List.map_congr_left (fun t ht => ?_)
      have h4 := h44 t ht
      by_cases h51 : t.val = 51
      · simp only [Function.comp, h51]
        rw [val_51, val_51]
      · simp only [Function.comp]
        rw [not_share lh h51, val_same hn h4 h51]
  rw [retry_shared, hmap]
  cases hc : lh2.cookie with
  | none =>
    rw [hc] at hck
    simp only [Option.map_none] at hck
    rw [hck]
    simp [linkHelloOf, hr, hs]
  | some c =>
    rw [hc] at hck
    simp only [Option.map_some] at hck
    rw [hck]
    simp only [Option.isSome_some, linkHelloOf, hr, hs]
    rw [linkOrder_at seed, List.map_append, List.map_cons, List.map_take, List.map_drop]
    congr 2
    simp [linkValOf, messages.extension_type.COOKIE, hc]

/-! ## The first flight -/

/-- The link hello `lh` of the state `h`, for the server name `nm`. -/
structure LinkOf (h : link.Hello P H K E D) (nm : List Std.U8) (lh : link.hello.LinkHello) :
    Prop where
  random : lh.random = h.random
  sid : lh.session_id = h.session_id
  seed : lh.order_seed = h.order_seed
  sni : lh.server_name.val = nm
  group : lh.share_group.val = 29
  share : lh.share.val = h.public.val.take h.public_len.val
  cookie : lh.cookie = none

/-- The link client's `Hello`: the first link hello `hD` it sent for the server name `nm`, the
1.3 view `hV` of it, and the X25519 key it keeps for the share. -/
structure LinkCore (inst : provider.Provider P H K E D) (h : link.Hello P H K E D)
    (nm : List Std.U8) (hV hD : Tls.Spec.Hello) : Prop where
  lh : ∃ lh, LinkOf h nm lh ∧ hD.hello = linkHelloOf lh (linkOrder h.order_seed false) ∧
    hV.hello = linkView lh
  view : hV = { hD with hello := hV.hello }
  sent : Tls.Spec.encodeClientHello hD.hello = .ok (bs h.first.val) ∧
    hD.messages = [bs h.first.val] ∧ hD.retry = none ∧
    hD.cookieAt = some (linkCookieAt h.order_seed)
  short : h.first.val.length ≤ 2 ^ 14
  key : ∃ key, hD.keys = [(.x25519, key)] ∧
    Generated inst h.share (.x25519, key) (bs (h.public.val.take h.public_len.val))
  plen : h.public_len.val ≤ 1665
  nmLen : 1 ≤ nm.length ∧ nm.length ≤ 253

/-- What `start` leaves: `LinkCore`, the ClientHello in one record, and an empty inbox. -/
structure LinkStarted (inst : provider.Provider P H K E D) (h : link.Hello P H K E D)
    (nm : List Std.U8) (hV hD : Tls.Spec.Hello) : Prop where
  core : LinkCore inst h nm hV hD
  out : bs h.out.val = Tls.Spec.encodeRecord 22 0x0301 (bs h.first.val)
  inbox : h.inbox = ⟨alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, 0#usize, 0#usize⟩

/-- `link::start`: the first flight, or an error of the provider or the encoder. -/
theorem link_start_spec {pinst : prf.PrfProvider P H K E D} {p : P}
    (law : GenLaw pinst.providerProviderInst p) (hdit : Ccs12P.DitHolds)
    (nm : Slice Std.U8) (hn1 : 1 ≤ nm.val.length) (hn : nm.val.length ≤ 253) :
    link.start pinst p nm ⦃ r => match r with
      | .Ok h => ∃ hV hD, LinkStarted pinst.providerProviderInst h nm.val hV hD
      | .Err e => LocalErr e ⦄ := by
  have hprov : LocalErr .Provider := Or.inr (Or.inl rfl)
  have hconf : LocalErr .Config := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  unfold link.start
  rw [show ecc_field.dit.dit_state.holds = ok true from hdit]
  simp only [bind_ok, massert, ↓reduceIte, lift, Array.to_slice_mut]
  have hrand := law.random
  step with hrand as ⟨r, s1, hs1⟩
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,
      link.start.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, MessageP.residual_err, hprov]
  | Ok u =>
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hd : (Array.to_slice (Array.from_slice (Array.repeat 66#usize 0#u8) s1)).val = s1.val := by
    rw [Array.val_to_slice, Array.from_slice_val _ _ (by simpa using hs1)]
  have h66 : s1.val.length = 66 := by simpa [Slice.length] using hs1
  step with core.slice.Slice.split_at.spec (Array.to_slice (Array.from_slice (Array.repeat 66#usize 0#u8) s1)) 32#usize (by simp only [Slice.length, hd, h66]; decide)
    as ⟨ra, rest, hra1, hrest1, hra, hrest⟩
  step with core.slice.Slice.split_at.spec rest 32#usize (by simp [Slice.length] at hrest1 ⊢; omega)
    as ⟨si, sd, hsi1, hsd1, hsi, hsd⟩
  step as ⟨r2, hr2⟩
  cases r2 with
  | Err _ => exact absurd (by simpa using hra1) hr2
  | Ok va =>
  simp only [bind_ok]
  step as ⟨r4, hr4⟩
  cases r4 with
  | Err _ => exact absurd (by simpa using hsi1) hr4
  | Ok vs =>
  simp only [bind_ok]
  step as ⟨r6, hr6⟩
  cases r6 with
  | Err _ =>
    exfalso; apply hr6
    have : rest.length = 34 := by rw [hrest1]; simp only [Slice.length, hd, h66]
    show sd.length = 2
    omega
  | Ok vd =>
  simp only [bind_ok]
  step with generate_spec law group.NamedGroup.X25519 (Array.repeat 1665#usize 0#u8)
    as ⟨x8, pub, hg⟩
  cases x8 with
  | Err e =>
    obtain ⟨rfl, -⟩ := hg
    simp [MessageP.branch_err, MessageP.residual_err, hprov]
  | Ok x =>
  obtain ⟨sh, plen⟩ := x
  obtain ⟨hpl, hsg, key, hgen⟩ := hg
  simp only [MessageP.branch_ok, bind_ok, uncurry_apply_pair, group.NamedGroup.code, lift]
  step with PrfP.get_range_to_spec (Array.to_slice pub) plen (by simp [Slice.length]; omega)
    as ⟨o, t, hot, ht1, ht2⟩
  subst hot
  simp only [core.option.Option.unwrap_or_default, bind_ok]
  simp only [Array.val_to_slice] at ht1
  let lh : link.hello.LinkHello :=
    ⟨va, vs, core.num.U16.from_be_bytes vd, nm, 29#u16, t, none⟩
  have hfl : LinkFloors lh := ⟨hn1, by
      show 1 ≤ t.val.length
      have := hgen.2.2; rw [bs_size] at this; rw [ht1]; exact this,
    fun c hc => by cases hc⟩
  step with link_hello_spec lh hfl as ⟨r9, hr9⟩
  cases r9 with
  | Err e =>
    simp [core.result.Result.map_err,
      link.start.closure_4.Insts.CoreOpsFunctionFnOnceTupleOverflowError.call_once,
      MessageP.branch_err, MessageP.residual_err, hconf]
  | Ok ch =>
  simp only [core.result.Result.map_err, MessageP.branch_ok, bind_ok]
  have hcd : (alloc.vec.Vec.deref ch).val = ch.val := SessionP.deref_val ch
  apply WP.spec_bind (push_hs_spec (alloc.vec.Vec.new Std.U8) 769#u16 (alloc.vec.Vec.deref ch)
    (by simp; have := usize_big; omega))
  rintro ⟨r11, out⟩ hpush
  simp only [uncurry_apply_pair]
  cases r11 with
  | Err e =>
    obtain ⟨rfl, -⟩ := hpush
    simp [MessageP.branch_err, MessageP.residual_err, hconf]
  | Ok _ =>
  obtain ⟨h14, hob⟩ := hpush
  rw [hcd] at h14 hob
  simp only [MessageP.branch_ok, bind_ok, inbox.Inbox.new, WP.spec_ok]
  refine ⟨⟨linkView lh, [bs ch.val], [(.x25519, key)], none, some (linkCookieAt lh.order_seed)⟩,
    ⟨linkHelloOf lh (linkOrder lh.order_seed false), [bs ch.val], [(.x25519, key)], none,
      some (linkCookieAt lh.order_seed)⟩,
    ⟨⟨⟨lh, ⟨rfl, rfl, rfl, rfl, rfl, ht1, rfl⟩, rfl, rfl⟩, rfl, ⟨hr9, rfl, rfl, rfl⟩, h14,
      ⟨key, rfl, hgen⟩, hpl, hn1, hn⟩, ?_, rfl⟩⟩
  rw [hob]; simp [bs_nil]

section Core

variable {inst : provider.Provider P H K E D} {h : link.Hello P H K E D} {nm : List Std.U8}
  {hV hD : Tls.Spec.Hello}

theorem LinkCore.keysV (hc : LinkCore inst h nm hV hD) : hV.keys = hD.keys := by
  rw [hc.view]

/-- The `WAIT_SH` that `decide` makes holds the 1.3 view. -/
theorem LinkCore.rep (hc : LinkCore inst h nm hV hD) {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (env : handshake.Env P V) {od : handshake.OfferData}
    (ho : LinkOffer od h.random h.session_id 29#u16) :
    HelloRepG true inst Abs env
      ⟨.First h.first none, Array.make 3#usize [some h.share, none, none], od⟩ hV := by
  obtain ⟨lh, hlo, -, hVh⟩ := hc.lh
  obtain ⟨key, hk, hgen⟩ := hc.key
  have ho' : LinkOffer od lh.random lh.session_id 29#u16 := by rw [hlo.random, hlo.sid]; exact ho
  refine ⟨ho.bounds, ?_, ?_, ?_, fun ch sa hp => ?_⟩
  · obtain ⟨c, hc1, hc2⟩ := ho'.rep (UScalar.eq_of_val_eq (by rw [hlo.group]; rfl))
    exact ⟨c, hc1, by rw [hc2, hVh]⟩
  · refine ⟨[h.share], by simp, by simp [Array.make], ?_⟩
    rw [hc.keysV, hk]
    exact List.Forall₂.cons hgen.1 List.Forall₂.nil
  · have hr := hc.sent.2.2.1
    have hm := hc.sent.2.1
    refine ⟨by rw [hc.view]; exact hr, ?_, ?_⟩
    · rw [hc.view]; dsimp only; rw [hm, SessionP.deref_val]
    · have := hc.short; omega
  · injection hp with h1 h2
    exact Or.inl h2.symm

/-- The 1.3 view of the first link hello is the link hello but for TLS 1.2's types. -/
theorem LinkCore.sim (hc : LinkCore inst h nm hV hD) : HelloSimX L13 hV hD := by
  obtain ⟨lh, -, hDh, hVh⟩ := hc.lh
  refine ⟨by rw [hc.view], by rw [hc.view], by rw [hc.view], ?_⟩
  rw [hVh, hDh]
  exact link_sim lh (linkOrder_perm _ false)

end Core

/-- An X25519 key share is 32 octets (RFC 7748 section 5). -/
theorem x25519_share_size {key : Tls.Spec.ClientKey} {pub : ByteArray}
    (h : Tls.Spec.clientShare .x25519 key = some pub) : pub.size = 32 := by
  simp [Tls.Spec.clientShare, Tls.Spec.NamedGroup.parts, Tls.Spec.ecdhePublic] at h
  subst h
  simp [Tls.Spec.ofList, Ecc.Spec.X25519.x25519, Ecc.Spec.Montgomery.encodeUCoordinate,
    Ecc.Spec.X25519.bits, ByteArray.size]

theorem encode_point_size (C : Ecc.Spec.Curve) (P : Ecc.Spec.Point C.F) :
    (C.encodePoint false P).length ≤ 2 * C.fieldLen + 1 := by
  cases P with
  | infinity => simp [Ecc.Spec.Curve.encodePoint]
  | affine x y =>
    simp [Ecc.Spec.Curve.encodePoint, Ecc.Spec.Fp.toOctets, Ecc.Spec.integerToOctets,
      Ecc.Spec.Curve.fieldLen]
    omega

theorem p256_len : Ecc.Spec.P256.curve.fieldLen = 32 := by decide +kernel
theorem p384_len : Ecc.Spec.P384.curve.fieldLen = 48 := by decide +kernel

/-- A secp256r1 or secp384r1 key share is at most 97 octets (RFC 8446 section 4.2.8.2). -/
theorem curve_share_size {g : Tls.Spec.NamedGroup} {key : Tls.Spec.ClientKey} {pub : ByteArray}
    (hg : g = .secp256r1 ∨ g = .secp384r1) (h : Tls.Spec.clientShare g key = some pub) :
    pub.size ≤ 97 := by
  rcases hg with rfl | rfl <;>
  · simp only [Tls.Spec.clientShare, Tls.Spec.NamedGroup.parts, Tls.Spec.ecdhePublic] at h
    split_ifs at h
    swap
    · simp at h
    simp only [Option.some.injEq, Option.bind_eq_bind, Option.bind_some] at h
    replace h := Option.some.inj h
    subst h
    first
      | (have := encode_point_size Ecc.Spec.P256.curve
            (Ecc.Spec.P256.curve.publicKey (Tls.Spec.bytesToNat key.ecdh))
         rw [p256_len] at this; simp [Tls.Spec.ofList, ByteArray.size]; omega)
      | (have := encode_point_size Ecc.Spec.P384.curve
            (Ecc.Spec.P384.curve.publicKey (Tls.Spec.bytesToNat key.ecdh))
         rw [p384_len] at this; simp [Tls.Spec.ofList, ByteArray.size]; omega)

/-- A HelloRetryRequest's group is one the client offered and sent no share for. -/
theorem hrr_group {o : Tls.Spec.Offer} {b : Tls.Spec.ServerHello} {r : Tls.Spec.RetryRequest}
    (h : Tls.Spec.checkHelloRetryRequest o b = .ok r) {c : Nat} (hc : r.selectedGroup = some c) :
    c ∈ o.supportedGroups ∧ c ∉ o.keyShareGroups := by
  unfold Tls.Spec.checkHelloRetryRequest at h
  obtain ⟨v, -, h⟩ := except_inv h
  dsimp (config := { zeta := true }) only at h
  have fin : ∀ (x : Bool) (q : Tls.Spec.RetryRequest),
      (Tls.Spec.ensure x .illegalParameter >>= fun _ => (pure q : Except _ _)) = Except.ok r →
      r = q := by
    intro x q hq
    obtain ⟨_, -, hq⟩ := except_inv hq
    injection hq with hq
    exact hq.symm
  cases hf : Tls.Spec.findExtension Tls.Spec.ExtensionType.keyShare b.extensions with
  | none =>
    simp only [hf] at h
    obtain ⟨u, hu0, h⟩ := except_inv h
    injection hu0 with hu0
    subst hu0
    rw [fin _ _ h] at hc; cases hc
  | some e =>
    simp only [hf] at h
    cases e
    all_goals try
      (obtain ⟨u, hu0, h⟩ := except_inv h
       injection hu0 with hu0
       subst hu0
       rw [fin _ _ h] at hc
       cases hc)
    rename_i g
    obtain ⟨u, hu, h⟩ := except_inv h
    obtain ⟨u2, hu0, h⟩ := except_inv h
    injection hu0 with hu0
    subst hu0
    rw [fin _ _ h] at hc
    cases hc
    simp only [Tls.Spec.ensure] at hu
    split_ifs at hu with hh
    simp at hh
    exact ⟨hh.1, hh.2⟩

end TlsClient.LinkP
