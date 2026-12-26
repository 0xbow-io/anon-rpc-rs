import TlsClient.Proofs.DualMeaning
import TlsClient.Proofs.Public12

/-!
# The dual client's other calls

`Core::read`, `write`, `consume_output` and `release_buffers` (`src/versions/dual.rs`) keep
`CoreInv`, so the dual specification's meaning holds between any two calls. A phase that has
failed stays failed with its refusal: `input` returns its error and changes nothing.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.MessageP TlsClient.ScheduleP
open TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-! ## Calls that returned -/

theorem drop_ok {α : Type} {v : alloc.vec.Vec Std.U8} {n : Std.Usize}
    {k : alloc.vec.Vec Std.U8 → Result α} {y : α}
    (h : (do massert (n ≤ alloc.vec.Vec.len v); let w ← connection.drop_front v n; k w) = ok y) :
    n.val ≤ v.val.length ∧ ∃ w : alloc.vec.Vec Std.U8, w.val = v.val.drop n.val ∧ k w = ok y := by
  obtain ⟨u, hu, h⟩ := bind_ok_run h
  have hn : n ≤ alloc.vec.Vec.len v := (massert_ok _).mp (by cases u; exact hu)
  have hn' : n.val ≤ v.val.length := by
    simpa using (show n.val ≤ (alloc.vec.Vec.len v).val from hn)
  obtain ⟨w, hw, h⟩ := bind_ok_run h
  unfold connection.drop_front at hw
  rw [if_pos hn'] at hw
  refine ⟨hn', w, ?_, h⟩
  rw [← Result.ok_injective hw]
  simp

theorem left_drop {out q : alloc.vec.Vec Std.U8} (h : Left out q) (n : Nat)
    {w : alloc.vec.Vec Std.U8} (hw : w.val = out.val.drop n) : Left w q := by
  obtain ⟨pre, hpre⟩ := h
  refine ⟨pre ++ bs (out.val.take n), ?_⟩
  rw [ByteArray.append_assoc, hw, ← bs_append, List.take_append_drop]
  exact hpre

theorem hello_drop {hl : versions.dual.Hello P H K E D} (h : HelloOut hl) (n : Nat)
    {w : alloc.vec.Vec Std.U8} (hw : w.val = hl.out.val.drop n) : HelloOut { hl with out := w } := by
  obtain ⟨pre, hpre⟩ := h
  refine ⟨pre ++ bs (hl.out.val.take n), ?_⟩
  show _ ++ bs w.val = _
  rw [ByteArray.append_assoc, hw, ← bs_append, List.take_append_drop]
  exact hpre

theorem core_out {inst : provider.Provider P H K E D} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {env : handshake.Env P V} {hl : versions.dual.Hello P H K E D} {hV hD : Tls.Spec.Hello}
    (hc : HelloCore inst Abs env hl hV hD) (w : alloc.vec.Vec Std.U8) :
    HelloCore inst Abs env { hl with out := w } hV hD := by
  cases hc
  constructor <;> assumption

/-- `Connection::read` keeps the phase and what the connection has queued. -/
theorem read13_frame {inst : provider.Provider P H K E D} {c c1 : connection.Connection P H K E D}
    {out out' : Slice Std.U8} {r : core.result.Result Std.Usize error.Error}
    (h : connection.Connection.read inst c out = ok (r, c1, out')) :
    c1.phase = c.phase ∧ c1.io = c.io := by
  unfold connection.Connection.read at h
  split_ifs at h
  · split at h <;>
      (have := Result.ok_injective h
       simp only [Prod.mk.injEq] at this
       obtain ⟨-, rfl, -⟩ := this
       exact ⟨rfl, rfl⟩)
  · obtain ⟨i1, -, h⟩ := bind_ok_run h
    simp only [lift, bind_ok] at h
    obtain ⟨⟨s, back⟩, -, h⟩ := bind_ok_run h
    obtain ⟨i2, -, h⟩ := bind_ok_run h
    obtain ⟨s1, -, h⟩ := bind_ok_run h
    obtain ⟨s2, -, h⟩ := bind_ok_run h
    split_ifs at h
    · obtain ⟨v, -, h⟩ := bind_ok_run h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, -⟩ := this
      exact ⟨rfl, rfl⟩
    · have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, -⟩ := this
      exact ⟨rfl, rfl⟩

/-- `Connection12::read` keeps the phase and what the connection has queued. -/
theorem read12_frame {inst : provider.Provider P H K E D}
    {c c1 : tls12.connection.Connection12 P H K E D}
    {out out' : Slice Std.U8} {r : core.result.Result Std.Usize error.Error}
    (h : tls12.connection.Connection12.impl.read inst c out = ok (r, c1, out')) :
    c1.phase = c.phase ∧ c1.out = c.out ∧ c1.write = c.write := by
  unfold tls12.connection.Connection12.impl.read at h
  split_ifs at h
  · split at h <;>
      (have := Result.ok_injective h
       simp only [Prod.mk.injEq] at this
       obtain ⟨-, rfl, -⟩ := this
       exact ⟨rfl, rfl, rfl⟩)
  · obtain ⟨i1, -, h⟩ := bind_ok_run h
    simp only [lift, bind_ok] at h
    obtain ⟨i2, -, h⟩ := bind_ok_run h
    obtain ⟨o, -, h⟩ := bind_ok_run h
    obtain ⟨src, -, h⟩ := bind_ok_run h
    obtain ⟨⟨⟨dst, s1⟩, back⟩, -, h⟩ := bind_ok_run h
    obtain ⟨dst1, -, h⟩ := bind_ok_run h
    split_ifs at h
    · obtain ⟨v, -, h⟩ := bind_ok_run h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, -⟩ := this
      exact ⟨rfl, rfl, rfl⟩
    · have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, -⟩ := this
      exact ⟨rfl, rfl, rfl⟩

theorem spec_at {α : Type} {m : Result α} {a : α} {q : α → Prop} (h : m = ok a) (hs : m ⦃ q ⦄) :
    q a := by
  rw [h, WP.spec_ok] at hs; exact hs

theorem write13_failed {inst : provider.Provider P H K E D} {c : connection.Connection P H K E D}
    {e : error.Error} (he : c.phase = .Failed e) (p : P) (data : Slice Std.U8) :
    connection.Connection.write inst c p data = ok (.Err e, c) := by
  unfold connection.Connection.write connection.Connection.live
  rw [he]
  simp only [bind_ok, branch_err, residual_err]

theorem write12_failed {inst : provider.Provider P H K E D}
    {c : tls12.connection.Connection12 P H K E D} {e : error.Error} (he : c.phase = .Failed e)
    (data : Slice Std.U8) :
    tls12.connection.Connection12.impl.write inst c data = ok (.Err e, c) := by
  unfold tls12.connection.Connection12.impl.write tls12.connection.Connection12.live
  rw [he]
  simp only [bind_ok, branch_err, residual_err]

section
variable {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
  {cfg12 : Tls.Spec.Tls12.Config12 Pk} {auth : Tls.Spec.Authentication Pk}
  {rel : x509_verify.signature.PublicKey → Pk → Prop} {hV hD : Tls.Spec.Hello}

/-- `Core::read`: what the caller reads is the next application data, and `CoreInv` holds with
it read. -/
theorem core_read_inv {x y : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv) {out out' : Slice Std.U8}
    {n : Std.Usize}
    (h : versions.dual.Core.read pinst.providerProviderInst vinst x out = ok (.Ok n, y, out')) :
    CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD y seen (dlv ++ bs (out'.val.take n.val)) := by
  obtain ⟨hsim, sn, hsn, hl, hl12, hpi⟩ := hx
  unfold versions.dual.Core.read at h
  cases hph : x.phase with
  | Hello hl0 =>
    rw [hph] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    have e0 : dlv ++ bs (out.val.take (0#usize).val) = dlv := by simp
    rw [e0]
    exact ⟨hsim, sn, hsn, hl, hl12, hpi⟩
  | Tls13 c =>
    rw [hph] at h hpi
    obtain ⟨⟨r, c1, o1⟩, hr, hk⟩ := bind_ok_run h
    have := Result.ok_injective hk
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    obtain ⟨pre, post, h2, k0, hseen, hctx, hk0, hcho, hd⟩ := hpi
    refine ⟨hsim, sn, hsn, hl, hl12, pre, post, h2, k0, hseen, hctx, hk0, hcho, ?_⟩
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
    refine ⟨hsim, sn, hsn, hl, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, o0, l0, ?_⟩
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
theorem core_write_inv {x y : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv) {data : Slice Std.U8}
    {r : core.result.Result Std.Usize error.Error}
    (h : versions.dual.Core.write pinst.providerProviderInst vinst x data = ok (r, y))
    (hr : (∃ n, r = .Ok n) ∨ (r = .Err .BufferFull ∧ ∀ e, ¬ FailsWith y.phase e)) :
    CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD y seen dlv := by
  have hx0 := hx
  obtain ⟨hsim, sn, hsn, hl, hl12, hpi⟩ := hx
  unfold versions.dual.Core.write at h
  cases hph : x.phase with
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
    refine ⟨hsim, sn, hsn, hl, hl12, pre, post, h2, k0, hseen, hctx, hk0, hcho, ?_⟩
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
    · have hy := spec_at hw (write12_spec hl12.dit hd data)
      cases r1 with
      | Ok n =>
        obtain ⟨-, -, hd', -⟩ := hy
        exact ⟨hsim, sn, hsn, hl, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, _, _,
          Or.inl ⟨_, hd'⟩⟩
      | Err err =>
        rcases hy with ⟨-, rfl, -⟩ | ⟨-, hd'⟩ | hf
        · exact ⟨hsim, sn, hsn, hl, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, o0, l0,
            Or.inl ⟨c', hd⟩⟩
        · exact ⟨hsim, sn, hsn, hl, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, _, _,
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
    · exact absurd (show FailsWith x.phase e by rw [hph]; rfl) (hnf _)
  | Closed o =>
    rw [hph] at hpi
    exact hpi.elim

/-- `Core::consume_output` drops octets the caller has sent: `CoreInv` holds. -/
theorem core_consume_inv {x y : versions.dual.Core P V H K E D} {seen : List Std.U8}
    {dlv : ByteArray} (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv)
    {n : Std.Usize}
    (h : versions.dual.Core.consume_output pinst.providerProviderInst vinst x n = ok y) :
    CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD y seen dlv := by
  obtain ⟨hsim, sn, hsn, hl, hl12, hpi⟩ := hx
  unfold versions.dual.Core.consume_output at h
  cases hph : x.phase with
  | Hello hl0 =>
    rw [hph] at h hpi
    obtain ⟨-, w, hw, hk⟩ := drop_ok h
    obtain rfl := Result.ok_injective hk
    obtain ⟨hc, hout, hcfg, hrx, hdl, hu1, hu2⟩ := hpi
    exact ⟨hsim, sn, hsn, hl, hl12, core_out hc w, hello_drop hout n.val hw, hcfg, hrx, hdl, hu1, hu2⟩
  | Tls13 c =>
    rw [hph] at h hpi
    obtain ⟨c1, hc, hk⟩ := bind_ok_run h
    obtain rfl := Result.ok_injective hk
    have hc' := hc
    unfold connection.Connection.consume_output at hc'
    obtain ⟨hn, w, hw, hk'⟩ := drop_ok hc'
    obtain rfl := Result.ok_injective hk'
    obtain ⟨pre, post, h2, k0, hseen, hctx, hk0, hcho, hd⟩ := hpi
    refine ⟨hsim, sn, hsn, hl, hl12, pre, post, h2, k0, hseen, hctx, hk0, hcho, ?_⟩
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
    · exact ⟨hsim, sn, hsn, hl, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, _, _,
        Or.inl ⟨c', (spec_at hc (consume12_spec _ hd n hn)).1⟩⟩
    · exact ⟨hsim, sn, hsn, hl, hl12, L, z, W, hs0, r0, hseen, hL, hp, hpart, hr0, hfix, o0, l0,
        Or.inr ⟨e, he, k, hk, x1, hf⟩⟩
  | Failed e o =>
    rw [hph] at h hpi
    obtain ⟨-, w, hw, hk⟩ := drop_ok h
    obtain rfl := Result.ok_injective hk
    obtain ⟨w', hfi, before, out', hle, hfo, hleft⟩ := hpi
    exact ⟨hsim, sn, hsn, hl, hl12, w', hfi, before, out', hle, hfo, left_drop hleft n.val hw⟩
  | Closed o =>
    rw [hph] at hpi
    exact hpi.elim

/-- `Core::release_buffers` changes nothing that the model holds. -/
theorem core_release_eq (x : versions.dual.Core P V H K E D) :
    versions.dual.Core.release_buffers pinst.providerProviderInst vinst x = ok x := by
  unfold versions.dual.Core.release_buffers
  cases hph : x.phase with
  | Tls13 c =>
    simp only [release_buffers_spec, bind_ok]
    rw [← hph]
  | Tls12 c =>
    simp only [release12_spec, bind_ok]
    rw [← hph]
  | _ => rfl

/-- `Core::step` on a phase that has failed returns its error and changes nothing. -/
theorem step_failed (hdit : DitHolds) {x : versions.dual.Core P V H K E D} {sn : client.ServerName}
    (hsn : client.OwnedName.get x.server = ok sn) {e : error.Error} (hf : FailsWith x.phase e)
    (data : Slice Std.U8) :
    versions.dual.Core.step pinst vinst x data = ok (.Err e, x) := by
  unfold versions.dual.Core.step
  rw [hdit, bind_ok]
  simp only [massert, if_true, bind_ok]
  rw [hsn, bind_ok]
  simp only [lift, bind_ok]
  cases hph : x.phase with
  | Hello hl0 => rw [hph] at hf; exact hf.elim
  | Closed o => rw [hph] at hf; exact hf.elim
  | Failed e' o =>
    rw [hph] at hf
    change e' = e at hf
    subst hf
    rfl
  | Tls13 c =>
    rw [hph] at hf
    change c.phase = _ at hf
    simp only
    unfold connection.Connection.input connection.Connection.live
    rw [hf]
    simp only [bind_ok, branch_err, residual_err]
    show ok (_, { x with phase := _ }) = _
    rw [← hph]
  | Tls12 c =>
    rw [hph] at hf
    change c.phase = _ at hf
    simp only
    unfold tls12.connection.Connection12.input tls12.connection.Connection12.live
    rw [hf]
    simp only [bind_ok, branch_err, residual_err]
    show ok (_, { x with phase := _ }) = _
    rw [← hph]

/-- A phase that has failed stays failed with its error after `Core::read`. -/
theorem read_keeps_failed {x y : versions.dual.Core P V H K E D} {out out' : Slice Std.U8}
    {r : core.result.Result Std.Usize error.Error}
    (h : versions.dual.Core.read pinst.providerProviderInst vinst x out = ok (r, y, out'))
    {e : error.Error} (hf : FailsWith x.phase e) : FailsWith y.phase e := by
  unfold versions.dual.Core.read at h
  cases hph : x.phase with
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
theorem consume_keeps_failed {x y : versions.dual.Core P V H K E D} {n : Std.Usize}
    (h : versions.dual.Core.consume_output pinst.providerProviderInst vinst x n = ok y)
    {e : error.Error} (hf : FailsWith x.phase e) : FailsWith y.phase e := by
  unfold versions.dual.Core.consume_output at h
  cases hph : x.phase with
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
theorem write_failed_core {x : versions.dual.Core P V H K E D} {e : error.Error}
    (hf : FailsWith x.phase e) (data : Slice Std.U8) :
    versions.dual.Core.write pinst.providerProviderInst vinst x data = ok (.Err e, x) := by
  unfold versions.dual.Core.write
  cases hph : x.phase with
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
    show ok (_, { x with phase := _ }) = _
    rw [← hph]
  | Tls12 c =>
    rw [hph] at hf
    simp only
    rw [write12_failed hf, bind_ok]
    show ok (_, { x with phase := _ }) = _
    rw [← hph]

end

end TlsClient.DualP
