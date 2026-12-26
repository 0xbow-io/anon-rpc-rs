import TlsClient.Proofs.LinkNew
import TlsClient.Proofs.Construct

/-!
# The link client's construction errors

`LinkClient::new` fails before it reads an octet only with `Config` or `Provider` (`LinkCErr`):
`Config` only for a server name that is empty or longer than 253 octets (`LinkNameOk`), `Provider`
only after the provider returned an error (`ProviderFails`). The link ClientHello encodes in one
record for every name the client accepts (`link_hello_size`), so neither its encoding nor its record
refuses it. `link_new_ok` is the converse: an accepted name, with a provider that does not fail,
gives a link client.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP TlsClient.RecordP
  TlsClient.MessageP TlsClient.ScheduleP TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- A server name that `LinkClient::new` accepts: 1 to 253 octets (RFC 6066 section 3). -/
def LinkNameOk (server_name : Slice Std.U8) : Prop :=
  1 ≤ server_name.val.length ∧ server_name.val.length ≤ 253

/-- An error of `LinkClient::new`'s construction: `Config` for a name it does not accept, or
`Provider` after the provider returned an error. -/
def LinkCErr (inst : provider.Provider P H K E D) (p : P) (server_name : Slice Std.U8)
    (e : error.Error) : Prop :=
  (e = .Config ∧ ¬ LinkNameOk server_name) ∨ (e = .Provider ∧ ProviderFails inst p)

/-- Each extension a link hello sends without a cookie encodes to 4 to 264 octets. -/
theorem link_val_size (h : link.hello.LinkHello) (hn1 : 1 ≤ h.server_name.val.length)
    (hn : h.server_name.val.length ≤ 253) (hs1 : 1 ≤ h.share.val.length)
    (hs : h.share.val.length ≤ 97) {v : Nat} (hv : v ∈ linkTypes) :
    Rng (Tls.Spec.encodeExtension (linkValOf h v)) 4 264 := by
  have hgl : link.hello.GROUPS.val.length = 3 := by rw [link.hello.GROUPS.property]; simp
  have hsl : link.hello.SCHEMES.val.length = 9 := by rw [link.hello.SCHEMES.property]; simp
  simp only [linkTypes, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show Rng (Tls.Spec.encodeExtension (.serverNameList [⟨0, bs h.server_name.val⟩])) 4 264
    exact rng_mono (rng_sni (by rw [bs_size]; omega) (by rw [bs_size]; omega)) (by omega)
      (le_refl _)
  · show Rng (Tls.Spec.encodeExtension (.opaque 5 (bs [1#u8, 0#u8, 0#u8, 0#u8, 0#u8]))) 4 264
    exact rng_mono (rng_opaque 5 _ (by decide) (by simp)) (by omega) (by simp)
  · show Rng (Tls.Spec.encodeExtension (.supportedGroups (link.hello.GROUPS.val.map (·.val)))) 4 264
    exact rng_mono (rng_groups (u16s_lt _) (by simp [hgl]) (by simp [hgl])) (by omega) (by omega)
  · show Rng (Tls.Spec.encodeExtension (.opaque 11 (bs [1#u8, 0#u8]))) 4 264
    exact rng_mono (rng_opaque 11 _ (by decide) (by simp)) (by omega) (by simp)
  · show Rng (Tls.Spec.encodeExtension
      (.signatureAlgorithms (link.hello.SCHEMES.val.map (·.val)))) 4 264
    exact rng_mono (rng_schemes (u16s_lt _) (by simp [hsl]) (by simp [hsl])) (by omega) (by omega)
  · show Rng (Tls.Spec.encodeExtension (.opaque 23 ByteArray.empty)) 4 264
    exact rng_mono (rng_opaque 23 _ (by decide) (by simp)) (by omega) (by simp)
  · show Rng (Tls.Spec.encodeExtension (.supportedVersionsClient [0x0304, 0x0303])) 4 264
    exact rng_mono (rng_versions (by decide) (by decide) (by decide)) (by omega) (by omega)
  · show Rng (Tls.Spec.encodeExtension (.opaque 45 (bs [1#u8, 1#u8]))) 4 264
    exact rng_mono (rng_opaque 45 _ (by decide) (by simp)) (by omega) (by simp)
  · show Rng (Tls.Spec.encodeExtension
      (.keyShareClient [⟨h.share_group.val, bs h.share.val⟩])) 4 264
    have he := rng_entry (e := ⟨h.share_group.val, bs h.share.val⟩) (u16_lt _)
      (by show 1 ≤ (bs h.share.val).size; rw [bs_size]; omega)
      (by show (bs h.share.val).size ≤ _; rw [bs_size]; omega)
    have := rng_shares_by (rngl_one he) (by show 4 + (bs h.share.val).size ≤ _; rw [bs_size]; omega)
    refine rng_mono this (by omega) ?_
    show 6 + (4 + (bs h.share.val).size) ≤ 264
    rw [bs_size]; omega

/-- **The link ClientHello encodes in one record** (RFC 8446 section 5.1) for a server name of 1
to 253 octets and a key share of 1 to 97 octets, in any order of its extensions. -/
theorem link_hello_size (h : link.hello.LinkHello) (hn1 : 1 ≤ h.server_name.val.length)
    (hn : h.server_name.val.length ≤ 253) (hs1 : 1 ≤ h.share.val.length)
    (hs : h.share.val.length ≤ 97) (seed : Std.U16) :
    ∃ c, Tls.Spec.encodeClientHello (linkHelloOf h (linkOrder seed false)) = .ok c ∧
      c.size ≤ 2 ^ 14 := by
  have hp := linkOrder_perm seed false
  have hlen : (linkOrder seed false).length = 9 := by
    have := hp.length_eq; simp only [List.length_map] at this; rw [this]; rfl
  have hx : RngL Tls.Spec.encodeExtension (linkHelloOf h (linkOrder seed false)).extensions
      (4 * 9) (264 * 9) := by
    have := rngl_all (f := Tls.Spec.encodeExtension)
      (l := (linkOrder seed false).map fun t => linkValOf h t.val) (lo := 4) (hi := 264)
      (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        refine link_val_size h hn1 hn hs1 hs ?_
        have := hp.mem_iff.mp (List.mem_map_of_mem (f := (·.val)) ht)
        simpa [linkBase] using this)
    exact rngl_mono this (by simp [hlen]) (by simp [hlen])
  have h13 : link.hello.SUITES_13.val.length = 3 := by rw [link.hello.SUITES_13.property]; simp
  have h12 : link.hello.SUITES_12.val.length = 6 := by rw [link.hello.SUITES_12.property]; simp
  obtain ⟨c, hc, hcs⟩ := hello_size (linkHelloOf h (linkOrder seed false)) (by simp [linkHelloOf])
    (by simp [linkHelloOf]) rfl
    (by
      intro x hx
      simp only [linkHelloOf, List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | rfl
      · exact u16_lt y
      · exact u16_lt y
      · decide)
    (by simp [linkHelloOf]) (by simp [linkHelloOf, h13, h12]) hx (by omega) (by omega)
  exact ⟨c, hc, by omega⟩

/-- `link::start` (`link_start_spec`) with its errors: only `Provider`, after the provider returned
an error. -/
theorem link_start_err_spec {pinst : prf.PrfProvider P H K E D} {p : P}
    (law : GenLaw pinst.providerProviderInst p) (hdit : Ccs12P.DitHolds)
    (nm : Slice Std.U8) (hn1 : 1 ≤ nm.val.length) (hn : nm.val.length ≤ 253) :
    link.start pinst p nm ⦃ r => ∀ e, r = .Err e →
      e = .Provider ∧ ProviderFails pinst.providerProviderInst p ⦄ := by
  unfold link.start
  rw [show ecc_field.dit.dit_state.holds = ok true from hdit]
  simp only [bind_ok, massert, ↓reduceIte, lift, Array.to_slice_mut]
  step with random_fails law _ as ⟨r, s1, hs1, hpf⟩
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,
      link.start.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, MessageP.residual_err]
    exact hpf e rfl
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
    obtain ⟨rfl, hf⟩ := hg
    simp [MessageP.branch_err, MessageP.residual_err]
    exact hf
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
  have ht32 : t.val.length = 32 := by
    have := x25519_share_size hgen.2.1
    rw [bs_size] at this; rw [ht1]; exact this
  obtain ⟨c, hc, hcs⟩ := link_hello_size lh hn1 hn hfl.keyShare (by show t.val.length ≤ 97; omega)
    lh.order_seed
  step with link_hello_spec lh hfl as ⟨r9, hr9⟩
  cases r9 with
  | Err e =>
    exfalso
    have hm : cache.MAX_NAME_LEN.val = 253 := by simp [cache.MAX_NAME_LEN]
    have hs : link.hello.MAX_SHARE.val = 97 := by simp [link.hello.MAX_SHARE]
    rcases hr9 with h1 | h1 | h1
    · rw [hm] at h1; exact absurd h1 (by show ¬ 253 < nm.val.length; omega)
    · rw [hs] at h1; exact absurd h1 (by show ¬ 97 < t.val.length; omega)
    · exact h1 c hc
  | Ok ch =>
  simp only [core.result.Result.map_err, MessageP.branch_ok, bind_ok]
  have hcd : (alloc.vec.Vec.deref ch).val = ch.val := SessionP.deref_val ch
  apply WP.spec_bind (push_hs_spec (alloc.vec.Vec.new Std.U8) 769#u16 (alloc.vec.Vec.deref ch)
    (by simp; have := usize_big; omega))
  rintro ⟨r11, out⟩ hpush
  simp only [uncurry_apply_pair]
  cases r11 with
  | Err e =>
    exfalso
    obtain ⟨-, -, hlong⟩ := hpush
    obtain rfl := ok_inj (hr9.symm.trans hc)
    rw [bs_size] at hcs
    rw [hcd] at hlong
    omega
  | Ok _ =>
  simp only [MessageP.branch_ok, bind_ok, inbox.Inbox.new, WP.spec_ok]
  intro e he
  cases he

/-- `LinkClient::new`'s errors: `LinkCErr`. -/
theorem link_new_errs {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    (hguard : VersionsP.DitReturns) (p : P) (config : link.LinkConfig V) (server_name : Slice Std.U8)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds) :
    link.LinkClient.new pinst vinst p config server_name ⦃ r => ∀ e, r = .Err e →
      LinkCErr pinst.providerProviderInst p server_name e ⦄ := by
  obtain ⟨g, hg⟩ := hguard
  unfold link.LinkClient.new
  rw [hg, bind_ok, is_empty_ok]
  simp only [bind_ok]
  split_ifs with hemp hbig
  · simp only [WP.spec_ok]
    rintro e ⟨⟩
    refine Or.inl ⟨rfl, fun h => ?_⟩
    have := h.1
    simp only [decide_eq_true_eq] at hemp
    rw [hemp] at this
    simp at this
  · simp only [WP.spec_ok]
    rintro e ⟨⟩
    refine Or.inl ⟨rfl, fun h => ?_⟩
    have : (Slice.len server_name).val > cache.MAX_NAME_LEN.val := hbig
    simp [Slice.len_val, cache.MAX_NAME_LEN, Slice.length] at this
    have := h.2
    omega
  have hn1 : 1 ≤ server_name.val.length := by
    have : server_name.val ≠ [] := fun h => hemp (by simp [h])
    exact List.length_pos_iff.mpr this
  have hn : server_name.val.length ≤ 253 := by
    have : ¬ (Slice.len server_name).val > cache.MAX_NAME_LEN.val := fun h => hbig h
    simp [Slice.len_val, cache.MAX_NAME_LEN] at this
    simpa [Slice.length] using this
  step with Array.to_slice_mut_spec as ⟨s, back, hs', hback⟩
  step with PrfP.copy_prefix_spec _ s server_name as ⟨k, s1, hk, hs1⟩
  step with link_start_err_spec glaw hdit server_name hn1 hn as ⟨r, hr⟩
  cases r with
  | Err e => question; rintro e' ⟨⟩; exact Or.inr (hr e rfl)
  | Ok h =>
  question
  simp only [lift, bind_ok, WP.spec_ok]
  rintro e ⟨⟩

/-- `LinkClient::new` (`link_new_spec`) with its errors: `Config` only for a name it does not
accept, `Provider` only after the provider returned an error (`LinkCErr`). -/
theorem link_new_err_spec {pinst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hguard : VersionsP.DitReturns) (p : P) (config : link.LinkConfig V) (server_name : Slice Std.U8)
    (law : EnvOk (linkEnvOf p config server_name) →
      Laws pinst.providerProviderInst vinst Abs (linkEnvOf p config server_name) cfg)
    (law12 : ∀ o f, Laws12 pinst vinst (linkEnvOf p config server_name) Abs
      (cfg12Of auth (linkConfigOf config).alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds) :
    link.LinkClient.new pinst vinst p config server_name ⦃ r => match r with
      | .Ok x => x.provider = p ∧ x.config = linkConfigOf config ∧
          x.name.val.take x.name_len.val = server_name.val ∧ LinkBegun pinst vinst Abs cfg auth rel x
      | .Err e => LinkCErr pinst.providerProviderInst p server_name e ⦄ := by
  refine WP.spec_mono (DualP.spec_and (link_new_spec (Abs := Abs) (cfg := cfg) (auth := auth) (rel := rel)
    hguard p config server_name law law12 glaw hdit)
    (link_new_errs (vinst := vinst) hguard p config server_name glaw hdit)) fun r hr => ?_
  cases r with
  | Ok x => exact hr.1
  | Err e => exact hr.2 e rfl

/-- **`LinkClient::new` gives a link client** for a server name it accepts (`LinkNameOk`), over a
provider that does not fail. -/
theorem link_new_ok {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hguard : VersionsP.DitReturns) (p : P) (config : link.LinkConfig V) (server_name : Slice Std.U8)
    (law : EnvOk (linkEnvOf p config server_name) →
      Laws pinst.providerProviderInst vinst Abs (linkEnvOf p config server_name) cfg)
    (law12 : ∀ o f, Laws12 pinst vinst (linkEnvOf p config server_name) Abs
      (cfg12Of auth (linkConfigOf config).alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    (hn : LinkNameOk server_name) (hp : ¬ ProviderFails pinst.providerProviderInst p) :
    link.LinkClient.new pinst vinst p config server_name ⦃ r => ∃ x, r = .Ok x ∧
      x.provider = p ∧ x.config = linkConfigOf config ∧
        x.name.val.take x.name_len.val = server_name.val ∧
        LinkBegun pinst vinst Abs cfg auth rel x ⦄ := by
  refine WP.spec_mono (link_new_err_spec (vinst := vinst) (Abs := Abs) (cfg := cfg) (auth := auth)
    (rel := rel) hguard p config server_name law law12 glaw hdit) fun r hr => ?_
  cases r with
  | Ok x => exact ⟨x, rfl, hr⟩
  | Err e =>
    exfalso
    rcases hr with ⟨-, h⟩ | ⟨-, h⟩
    · exact h hn
    · exact hp h

end TlsClient.LinkP
