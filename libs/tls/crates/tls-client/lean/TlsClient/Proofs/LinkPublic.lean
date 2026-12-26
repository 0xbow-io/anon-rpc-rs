import TlsClient.Proofs.LinkMeaning
import TlsClient.Proofs.DualPublic

/-!
# The link client's other calls

`LinkClient::read`, `write` and `consume_output` (`src/link.rs`) keep `ClientInv`, so the link
client's meaning holds between any two calls. A state that has failed stays failed with its
refusal: `input` returns its error and changes nothing.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP TlsClient.RecordP
  TlsClient.MessageP TlsClient.ScheduleP TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

theorem link_out_drop {h : link.Hello P H K E D} (hout : LinkOut h) (n : Nat)
    {w : alloc.vec.Vec Std.U8} (hw : w.val = h.out.val.drop n) : LinkOut { h with out := w } := by
  obtain ⟨pre, hpre⟩ := hout
  refine ⟨pre ++ bs (h.out.val.take n), ?_⟩
  show _ ++ bs w.val = _
  rw [ByteArray.append_assoc, hw, ← bs_append, List.take_append_drop]
  exact hpre

theorem link_core_out {inst : provider.Provider P H K E D} {h : link.Hello P H K E D}
    {nm : List Std.U8} {hV hD : Tls.Spec.Hello}
    (hc : LinkCore inst h nm hV hD) (w : alloc.vec.Vec Std.U8) :
    LinkCore inst { h with out := w } nm hV hD := by
  obtain ⟨⟨lh, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hb, hb'⟩, h2, h3, h4, h5, h6, h7⟩ := hc
  exact ⟨⟨lh, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hb, hb'⟩, h2, h3, h4, h5, h6, h7⟩

section
variable {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
  {cfg12 : Tls.Spec.Tls12.Config12 Pk} {auth : Tls.Spec.Authentication Pk}
  {rel : x509_verify.signature.PublicKey → Pk → Prop} {hV hD : Tls.Spec.Hello}

/-- `Core::read`: what the caller reads is the next application data, and `CoreInv` holds with
it read. -/
theorem link_read_inv (hguard : VersionsP.DitReturns) {x y : link.LinkClient P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv) {out out' : Slice Std.U8}
    {n : Std.Usize}
    (h : link.LinkClient.read pinst vinst x out = ok (.Ok n, y, out')) :
    ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD y seen (dlv ++ bs (out'.val.take n.val)) := by
  obtain ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, hpi⟩ := hx
  obtain ⟨g, hg⟩ := hguard
  unfold link.LinkClient.read at h
  rw [hg, bind_ok] at h
  cases hph : x.link with
  | Hello hl0 =>
    rw [hph] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    have e0 : dlv ++ bs (out.val.take (0#usize).val) = dlv := by simp
    rw [e0]
    exact ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, hpi⟩
  | Tls13 c =>
    rw [hph] at h hpi
    obtain ⟨⟨r, c1, o1⟩, hr, hk⟩ := bind_ok_run h
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    obtain ⟨pre, post, h2, k0, hseen, hctx, hk0, hcho, hd⟩ := hpi
    refine ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, pre, post, h2, k0, hseen, hctx, hk0, hcho, ?_⟩
    rcases hd with ⟨c', hd⟩ | ⟨e, he, k, hk, out0, io, hf, hleft⟩
    · obtain ⟨n', hn', -, -, -, -, -, hd'⟩ := spec_at hr (read_spec hd out)
      cases hn'
      exact Or.inl ⟨c', hd'⟩
    · obtain ⟨f1, f2⟩ := read13_frame hr
      exact Or.inr ⟨e, by rw [f1]; exact he, k, hk, out0, io, hf, by rw [f2]; exact hleft⟩
  | Tls12 c =>
    rw [hph] at h hpi
    obtain ⟨⟨r, c1, o1⟩, hr, hk⟩ := bind_ok_run h
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    obtain ⟨L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, o0, l0, hd⟩ := hpi
    refine ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, o0, l0, ?_⟩
    rcases hd with ⟨c', hd⟩ | ⟨e, he, k, hk, x1, hf⟩
    · obtain ⟨n', hn', -, -, -, -, -, hd'⟩ := spec_at hr (read12_spec _ hd out)
      cases hn'
      exact Or.inl ⟨c', hd'⟩
    · exact Or.inr ⟨e, by rw [(read12_frame hr).1]; exact he, k, hk, x1, hf⟩
  | Failed e o =>
    rw [hph] at h
    have := Result.ok_injective h
    simp at this
  | Closed o =>
    rw [hph] at hpi
    exact hpi.elim

/-- `Core::write` that returned `Ok`, or `BufferFull` and the client has not failed: `CoreInv`
holds with nothing more read. -/
theorem link_write_inv (hguard : VersionsP.DitReturns) {x y : link.LinkClient P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv) {data : Slice Std.U8}
    {r : core.result.Result Std.Usize error.Error}
    (h : link.LinkClient.write pinst vinst x data = ok (r, y))
    (hr : (∃ n, r = .Ok n) ∨ (r = .Err .BufferFull ∧ ∀ e, ¬ FailsWith (toPhase y.link) e)) :
    ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD y seen dlv := by
  have hx0 := hx
  obtain ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, hpi⟩ := hx
  obtain ⟨g, hg⟩ := hguard
  unfold link.LinkClient.write at h
  rw [hg, bind_ok] at h
  cases hph : x.link with
  | Hello hl0 =>
    rw [hph] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact hx0
  | Tls13 c =>
    rw [hph] at h hpi
    obtain ⟨⟨r1, c1⟩, hw, hk⟩ := bind_ok_run h
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨pre, post, h2, k0, hseen, hctx, hk0, hcho, hd⟩ := hpi
    refine ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, pre, post, h2, k0, hseen, hctx, hk0, hcho, ?_⟩
    rcases hd with ⟨c', hd⟩ | ⟨e, he, k, hk, out0, io, hf, hleft⟩
    · have hy := spec_at hw (write_spec hl.hmac hl.key hd data)
      cases r1 with
      | Ok n =>
        obtain ⟨-, -, e, e', ws, o, -, hd', -⟩ := hy
        exact Or.inl ⟨_, hd'⟩
      | Err err =>
        rcases hy with ⟨-, rfl, -⟩ | ⟨-, e', o, hd', -⟩ | ⟨-, -, -, -, hf, -⟩
        · exact Or.inl ⟨c', hd⟩
        · exact Or.inl ⟨_, hd'⟩
        · rcases hr with ⟨n, hn⟩ | ⟨-, hnf⟩
          · cases hn
          · exact absurd hf (hnf _)
    · rw [write13_failed he] at hw
      have := Result.ok_injective hw
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rcases hr with ⟨n, hn⟩ | ⟨-, hnf⟩
      · cases hn
      · exact absurd he (hnf _)
  | Tls12 c =>
    rw [hph] at h hpi
    obtain ⟨⟨r1, c1⟩, hw, hk⟩ := bind_ok_run h
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, o0, l0, hd⟩ := hpi
    rcases hd with ⟨c', hd⟩ | ⟨e, he, k, hk, x1, hf⟩
    · have hy := spec_at hw (write12_spec hl12c.dit hd data)
      cases r1 with
      | Ok n =>
        obtain ⟨-, -, hd', -⟩ := hy
        exact ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, _, _,
          Or.inl ⟨_, hd'⟩⟩
      | Err err =>
        rcases hy with ⟨-, rfl, -⟩ | ⟨-, hd'⟩ | hf
        · exact ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, o0, l0,
            Or.inl ⟨c', hd⟩⟩
        · exact ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, _, _,
            Or.inl ⟨_, hd'⟩⟩
        · rcases hr with ⟨n, hn⟩ | ⟨-, hnf⟩
          · cases hn
          · exact absurd hf (hnf _)
    · rw [write12_failed he] at hw
      have := Result.ok_injective hw
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rcases hr with ⟨n, hn⟩ | ⟨-, hnf⟩
      · cases hn
      · exact absurd he (hnf _)
  | Failed e o =>
    rw [hph] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rcases hr with ⟨n, hn⟩ | ⟨-, hnf⟩
    · cases hn
    · exact absurd (show FailsWith (toPhase x.link) e by rw [hph]; rfl) (hnf _)
  | Closed o =>
    rw [hph] at hpi
    exact hpi.elim

/-- `Core::consume_output` drops octets the caller has sent: `CoreInv` holds. -/
theorem link_consume_inv {x y : link.LinkClient P V H K E D} {seen : List Std.U8}
    {dlv : ByteArray} (hx : ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv)
    {n : Std.Usize}
    (h : link.LinkClient.consume_output pinst vinst x n = ok y) :
    ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD y seen dlv := by
  obtain ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, hpi⟩ := hx
  unfold link.LinkClient.consume_output at h
  cases hph : x.link with
  | Hello hl0 =>
    rw [hph] at h hpi
    obtain ⟨-, w, hw, hk⟩ := drop_ok h
    obtain rfl := Result.ok_injective hk
    obtain ⟨hc, hout, hcfg, hrx, hdl, hu1, hu2⟩ := hpi
    exact ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, link_core_out hc w, link_out_drop hout n.val hw, hcfg, hrx, hdl, hu1, hu2⟩
  | Tls13 c =>
    rw [hph] at h hpi
    obtain ⟨c1, hc, hk⟩ := bind_ok_run h
    obtain rfl := Result.ok_injective hk
    have hc' := hc
    unfold connection.Connection.consume_output at hc'
    obtain ⟨hn, w, hw, hk'⟩ := drop_ok hc'
    obtain rfl := Result.ok_injective hk'
    obtain ⟨pre, post, h2, k0, hseen, hctx, hk0, hcho, hd⟩ := hpi
    refine ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, pre, post, h2, k0, hseen, hctx, hk0, hcho, ?_⟩
    rcases hd with ⟨c', hd⟩ | ⟨e, he, k, hk, out0, io, hf, hleft⟩
    · exact Or.inl ⟨c', (spec_at hc (consume_output_spec hd n hn)).1⟩
    · exact Or.inr ⟨e, he, k, hk, out0, io, hf, left_drop hleft n.val hw⟩
  | Tls12 c =>
    rw [hph] at h hpi
    obtain ⟨c1, hc, hk⟩ := bind_ok_run h
    obtain rfl := Result.ok_injective hk
    have hc' := hc
    unfold tls12.connection.Connection12.consume_output at hc'
    obtain ⟨hn, w, hw, hk'⟩ := drop_ok hc'
    obtain rfl := Result.ok_injective hk'
    obtain ⟨L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, o0, l0, hd⟩ := hpi
    rcases hd with ⟨c', hd⟩ | ⟨e, he, k, hk, x1, hf⟩
    · exact ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, _, _,
        Or.inl ⟨c', (spec_at hc (consume12_spec _ hd n hn)).1⟩⟩
    · exact ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, o0, l0,
        Or.inr ⟨e, he, k, hk, x1, hf⟩⟩
  | Failed e o =>
    rw [hph] at h hpi
    obtain ⟨-, w, hw, hk⟩ := drop_ok h
    obtain rfl := Result.ok_injective hk
    obtain ⟨w', hfi, before, out', hle, hfo, hleft⟩ := hpi
    exact ⟨hsim, hlen, sn, hsn, hl, hl12c, hl12, w', hfi, before, out', hle, hfo, left_drop hleft n.val hw⟩
  | Closed o =>
    rw [hph] at hpi
    exact hpi.elim

/-- A phase that has failed stays failed with its error after `Core::read`. -/
theorem link_read_keeps_failed (hguard : VersionsP.DitReturns) {x y : link.LinkClient P V H K E D} {out out' : Slice Std.U8}
    {r : core.result.Result Std.Usize error.Error}
    (h : link.LinkClient.read pinst vinst x out = ok (r, y, out'))
    {e : error.Error} (hf : FailsWith (toPhase x.link) e) : FailsWith (toPhase y.link) e := by
  obtain ⟨g, hg⟩ := hguard
  unfold link.LinkClient.read at h
  rw [hg, bind_ok] at h
  cases hph : x.link with
  | Hello hl0 => rw [hph] at hf; exact hf.elim
  | Closed o => rw [hph] at hf; exact hf.elim
  | Failed e' o =>
    rw [hph] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, -⟩ := this
    exact hf
  | Tls13 c =>
    rw [hph] at h hf
    obtain ⟨⟨r1, c1, o1⟩, hr, hk⟩ := bind_ok_run h
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, -⟩ := this
    show c1.phase = .Failed e
    rw [(read13_frame hr).1]; exact hf
  | Tls12 c =>
    rw [hph] at h hf
    obtain ⟨⟨r1, c1, o1⟩, hr, hk⟩ := bind_ok_run h
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, -⟩ := this
    show c1.phase = .Failed e
    rw [(read12_frame hr).1]; exact hf

/-- A phase that has failed stays failed with its error after `Core::consume_output`. -/
theorem link_consume_keeps_failed {x y : link.LinkClient P V H K E D} {n : Std.Usize}
    (h : link.LinkClient.consume_output pinst vinst x n = ok y)
    {e : error.Error} (hf : FailsWith (toPhase x.link) e) : FailsWith (toPhase y.link) e := by
  unfold link.LinkClient.consume_output at h
  cases hph : x.link with
  | Hello hl0 => rw [hph] at hf; exact hf.elim
  | Closed o => rw [hph] at hf; exact hf.elim
  | Failed e' o =>
    rw [hph] at h hf
    obtain ⟨-, w, -, hk⟩ := drop_ok h
    obtain rfl := Result.ok_injective hk
    exact hf
  | Tls13 c =>
    rw [hph] at h hf
    obtain ⟨c1, hc, hk⟩ := bind_ok_run h
    obtain rfl := Result.ok_injective hk
    unfold connection.Connection.consume_output at hc
    obtain ⟨-, w, -, hk'⟩ := drop_ok hc
    obtain rfl := Result.ok_injective hk'
    exact hf
  | Tls12 c =>
    rw [hph] at h hf
    obtain ⟨c1, hc, hk⟩ := bind_ok_run h
    obtain rfl := Result.ok_injective hk
    unfold tls12.connection.Connection12.consume_output at hc
    obtain ⟨-, w, -, hk'⟩ := drop_ok hc
    obtain rfl := Result.ok_injective hk'
    exact hf

/-- `Core::write` on a phase that has failed returns its error and changes nothing. -/
theorem link_write_failed (hguard : VersionsP.DitReturns) {x : link.LinkClient P V H K E D} {e : error.Error}
    (hf : FailsWith (toPhase x.link) e) (data : Slice Std.U8) :
    link.LinkClient.write pinst vinst x data = ok (.Err e, x) := by
  obtain ⟨g, hg⟩ := hguard
  unfold link.LinkClient.write
  rw [hg, bind_ok]
  cases hph : x.link with
  | Hello hl0 => rw [hph] at hf; exact hf.elim
  | Closed o => rw [hph] at hf; exact hf.elim
  | Failed e' o =>
    rw [hph] at hf
    change e' = e at hf
    subst hf
    rfl
  | Tls13 c =>
    rw [hph] at hf
    simp only
    rw [write13_failed hf, bind_ok]
    show ok (_, { x with link := _ }) = _
    rw [← hph]
  | Tls12 c =>
    rw [hph] at hf
    simp only
    rw [write12_failed hf, bind_ok]
    show ok (_, { x with link := _ }) = _
    rw [← hph]

end

end TlsClient.LinkP
