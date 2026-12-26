import TlsClient.Proofs.DualHello
import TlsClient.Proofs.Prf

/-!
# The ClientHello of the link client

`link::hello::write_hello` writes a ClientHello that offers TLS 1.3 and TLS 1.2: the TLS 1.3 suites,
then the TLS 1.2 suites and the `renegotiation_info` signaling suite, and nine extensions (ten with a
cookie) in an order that `extension_order` draws from the hello's seed. `linkHelloE` is what it
writes for an order, and `link_encode_spec` shows that `encode_link_hello` returns the
specification's encoding of `linkHelloOf` at the order `extension_order` gives, a permutation of
`linkBase`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.EncodeP

open TlsClient.CodecP TlsClient.MessageP
open Tls.Spec (EncodeError)

/-! ## What each extension holds -/

/-- The extension types of `link::hello::EXTENSIONS`, in its order. -/
def linkTypes : List Nat := [0, 5, 10, 11, 13, 23, 43, 45, 51]

/-- The extension types a link hello sends: `linkTypes`, and the cookie after a retry. -/
def linkBase (cookie : Bool) : List Nat := linkTypes ++ if cookie then [44] else []

/-- The body `link::hello::extension_body` writes for the extension type `t`. -/
def linkBodyE (h : link.hello.LinkHello) (t : Nat) : Except EncodeError ByteArray :=
  if t = 0 then framed 2 (cat (.ok (Tls.Spec.u8 0)) (framed 2 (.ok (bs h.server_name.val))))
  else if t = 5 then .ok (bs [1#u8, 0#u8, 0#u8, 0#u8, 0#u8])
  else if t = 10 then
    framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) link.hello.GROUPS.val)
  else if t = 11 then .ok (bs [1#u8, 0#u8])
  else if t = 13 then
    framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) link.hello.SCHEMES.val)
  else if t = 43 then
    cat (.ok (Tls.Spec.u8 4)) (cat (.ok (Tls.Spec.u16 0x0304)) (.ok (Tls.Spec.u16 0x0303)))
  else if t = 45 then .ok (bs [1#u8, 1#u8])
  else if t = 51 then
    framed 2 (cat (.ok (Tls.Spec.u16 h.share_group.val)) (framed 2 (.ok (bs h.share.val))))
  else if t = 44 then
    framed 2 (.ok (bs (match h.cookie with | none => [] | some c => c.val)))
  else .ok ByteArray.empty

/-- The extension of type `t` that `LinkHello::extension` writes. -/
def linkExtE (h : link.hello.LinkHello) (t : Nat) : Except EncodeError ByteArray :=
  extE t (linkBodyE h t)

/-! ## The writer calls -/

theorem slice_bytes_emit {n : Std.Usize} (w : codec.Writer) (l : List Std.U8) (hl : l.length = n.val)
    (hw : WWf w) :
    codec.Writer.bytes w (Array.to_slice (Array.make n l hl)) ⦃ x => Emit w (.ok (bs l)) x ⦄ := by
  have h := bytes_emit w (Array.to_slice (Array.make n l hl)) hw
  rwa [show (Array.to_slice (Array.make n l hl)).val = l from by simp [Array.to_slice]] at h

theorem list16_spec (w : codec.Writer) (s : Slice Std.U16) (hw : WWf w) :
    link.hello.list16 w s ⦃ x =>
      Emit w (framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) s.val)) x ∧ True ⦄ := by
  unfold link.hello.list16
  have hQ : OnOk (fun _ : Ret Unit => True) := fun _ _ _ => trivial
  have n2 : (2#usize).val = 2 := by simp
  refine tot_frame (q := ByteArray.empty) hw (St.refl hw) (by simp) (by simp)
    (by rw [n2]; exact Within.all _) (by passes) hQ ?_
  intro a w1 _ ha s1 i1
  rw [ByteArray.empty_append] at s1 i1
  question
  refine tot_step hw s1 (entries_spec u16_entry w1 s s1.wf) i1 (by passes) hQ ?_
  rintro _ w2 _ e2 h2 s2 -
  question
  refine tot_end (q := ByteArray.empty) (b := e2) hw s2 (by rw [n2] <;> simp)
    (by rw [ha] <;> simp) (by simp) (by simp) ?_ (by passes) hQ ?_
  · intro e he
    obtain ⟨b, hb, hl, _⟩ := framed_ok (by omega) (by omega) he
    rw [h2] at hb; rw [← ok_inj hb] at hl; rw [n2]; exact hl
  intro _ w3 _ hl3 s3
  question
  rw [n2] at hl3 s3
  refine ⟨⟨_, ?_, by simpa using s3⟩, trivial⟩
  rw [h2, framed_eq (n := 2) hl3]

/-- A body `framed 2 (p ++ framed 2 s)`: the server name's and the key share's. -/
theorem pair_within {p : ByteArray} {s : Slice Std.U8} {e : ByteArray}
    (he : framed 2 (cat (.ok p) (framed 2 (.ok (bs s.val)))) = .ok e) :
    e.size = 4 + p.size + (bs s.val).size ∧ (bs s.val).size < 256 ^ 2 ∧
      2 + p.size + (bs s.val).size < 256 ^ 2 := by
  obtain ⟨b, hb, hl, _, hs⟩ := framed_ok (by omega) (by omega) he
  obtain ⟨x, c, hx, hc, _, hz⟩ := cat_ok hb
  obtain ⟨d, hd, hl2, _, hs2⟩ := framed_ok (by omega) (by omega) hc
  rw [← ok_inj hx] at hz; rw [← ok_inj hd] at hs2 hl2
  omega

set_option maxHeartbeats 2000000 in
/-- `extension_body`: the body `linkBodyE` gives each type. -/
theorem link_body_spec (w : codec.Writer) (t : Std.U16) (h : link.hello.LinkHello) (hw : WWf w) :
    link.hello.extension_body w t h ⦃ x => Emit w (linkBodyE h t.val) x ∧ True ⦄ := by
  have hQ : OnOk (fun _ : Ret Unit => True) := fun _ _ _ => trivial
  have n2 : (2#usize).val = 2 := by simp
  have z2 : (Tls.Spec.uintBytes 2 0).size = 2 := uintBytes_size _ 0 (by simp) (by simp)
  unfold link.hello.extension_body
  split
  · -- server_name
    simp (config := { decide := true }) only [show (0#16#uscalar : Std.U16).val = 0 from rfl, linkBodyE, ite_true, ite_false]
    refine tot_frame (q := ByteArray.empty) hw (St.refl hw) (by simp) (by simp)
      (by rw [n2]; exact Within.all _) (by passes) hQ ?_
    intro a w1 _ ha s1 i1
    rw [ByteArray.empty_append] at s1 i1
    question
    refine tot_cat hw s1 i1 (also (u8_emit w1 _ s1.wf)) (by passes) hQ ?_
    rintro _ w2 _ e2 h2 s2 i2 -
    question
    refine tot_step hw s2 (also (vector_emit w2 _ h.server_name s2.wf (by simp) (by simp))) i2
      (by passes) hQ ?_
    rintro _ w3 _ e3 h3 s3 -
    rw [n2] at h3
    question
    refine tot_end (q := ByteArray.empty) (b := e2 ++ e3) hw s3
      (by rw [n2] <;> simp [ByteArray.append_assoc]) (by rw [ha] <;> simp) (by simp) (by simp) ?_
      (by passes) hQ ?_
    · intro e he
      obtain ⟨b, hb, hl, _⟩ := framed_ok (by omega) (by omega) he
      rw [h3] at hb
      try rw [ok_inj h2] at hb
      simp only [cat] at hb
      rw [← ok_inj hb] at hl; rw [n2]; exact hl
    intro _ w4 _ hl4 s4
    question
    rw [n2] at hl4 s4
    refine ⟨⟨_, ?_, by simpa using s4⟩, trivial⟩
    rw [h3]
    try rw [ok_inj h2]
    simp only [cat]
    rw [framed_eq (n := 2) hl4, ByteArray.size_append]
  · -- status_request
    simp (config := { decide := true }) only [show (5#16#uscalar : Std.U16).val = 5 from rfl, linkBodyE, ite_true, ite_false]
    simp only [lift, bind_ok, link.hello.OCSP]
    apply WP.spec_bind (slice_bytes_emit w _ (by simp) hw)
    rintro ⟨r, w1, b1⟩ h1
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨h1, trivial⟩
  · -- supported_groups
    simp (config := { decide := true }) only [show (10#16#uscalar : Std.U16).val = 10 from rfl, linkBodyE, ite_true, ite_false]
    simp only [lift, bind_ok]
    apply WP.spec_bind (list16_spec w (Array.to_slice link.hello.GROUPS) hw)
    rintro ⟨r, w1, b1⟩ ⟨h1, -⟩
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨by rw [Array.val_to_slice] at h1; exact h1, trivial⟩
  · -- ec_point_formats
    simp (config := { decide := true }) only [show (11#16#uscalar : Std.U16).val = 11 from rfl, linkBodyE, ite_true, ite_false]
    simp only [lift, bind_ok]
    apply WP.spec_bind (slice_bytes_emit w _ (by simp) hw)
    rintro ⟨r, w1, b1⟩ h1
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨h1, trivial⟩
  · -- signature_algorithms
    simp (config := { decide := true }) only [show (13#16#uscalar : Std.U16).val = 13 from rfl, linkBodyE, ite_true, ite_false]
    simp only [lift, bind_ok]
    apply WP.spec_bind (list16_spec w (Array.to_slice link.hello.SCHEMES) hw)
    rintro ⟨r, w1, b1⟩ ⟨h1, -⟩
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨by rw [Array.val_to_slice] at h1; exact h1, trivial⟩
  · -- supported_versions
    simp (config := { decide := true }) only [show (43#16#uscalar : Std.U16).val = 43 from rfl, linkBodyE, ite_true, ite_false]
    have t6 : messages.TLS13.val = 0x0304 := by simp [messages.TLS13]
    have t7 : messages.TLS12.val = 0x0303 := by simp [messages.TLS12]
    refine tot_cat hw (St.refl hw) (Within.all _) (also (u8_emit w _ hw)) (by passes) hQ ?_
    rintro _ w1 _ e1 h1 s1 i1 -
    rw [ByteArray.empty_append] at s1 i1
    question
    refine tot_cat hw s1 i1 (also (by rw [← t6]; exact u16_emit w1 _ s1.wf)) (by passes) hQ ?_
    rintro _ w2 _ e2 h2 s2 i2 -
    question
    apply WP.spec_bind (u16_emit w2 messages.TLS12 s2.wf)
    rintro ⟨r, w3, b3⟩ h3
    simp only [uncurry_apply_pair, WP.spec_ok]
    refine ⟨?_, trivial⟩
    cases r with
    | Ok u =>
      obtain ⟨e3, he3, s3⟩ := h3
      refine ⟨e1 ++ e2 ++ e3, ?_, s2.trans s3⟩
      rw [h1, h2, ← t7, he3]; simp [cat, ByteArray.append_assoc]
    | Err o =>
      intro e he
      rw [h1, h2] at he
      simp only [cat, Except.ok.injEq] at he
      have := h3 _ (by rw [t7])
      have hr := s2.room hw
      rw [← he]; simp only [ByteArray.size_append] at hr ⊢; omega
  · -- psk_key_exchange_modes
    simp (config := { decide := true }) only [show (45#16#uscalar : Std.U16).val = 45 from rfl, linkBodyE, ite_true, ite_false]
    simp only [lift, bind_ok, link.hello.PSK_DHE_KE]
    apply WP.spec_bind (slice_bytes_emit w _ (by simp) hw)
    rintro ⟨r, w1, b1⟩ h1
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨h1, trivial⟩
  · -- key_share
    simp (config := { decide := true }) only [show (51#16#uscalar : Std.U16).val = 51 from rfl, linkBodyE, ite_true, ite_false]
    refine tot_frame (q := ByteArray.empty) hw (St.refl hw) (by simp) (by simp)
      (by rw [n2]; exact Within.all _) (by passes) hQ ?_
    intro a w1 _ ha s1 i1
    rw [ByteArray.empty_append] at s1 i1
    question
    refine tot_cat hw s1 i1 (also (u16_emit w1 _ s1.wf)) (by passes) hQ ?_
    rintro _ w2 _ e2 h2 s2 i2 -
    question
    refine tot_step hw s2 (also (vector_emit w2 _ h.share s2.wf (by simp) (by simp))) i2
      (by passes) hQ ?_
    rintro _ w3 _ e3 h3 s3 -
    rw [n2] at h3
    question
    refine tot_end (q := ByteArray.empty) (b := e2 ++ e3) hw s3
      (by rw [n2] <;> simp [ByteArray.append_assoc]) (by rw [ha] <;> simp) (by simp) (by simp) ?_
      (by passes) hQ ?_
    · intro e he
      obtain ⟨b, hb, hl, _⟩ := framed_ok (by omega) (by omega) he
      rw [h3] at hb
      try rw [ok_inj h2] at hb
      simp only [cat] at hb
      rw [← ok_inj hb] at hl; rw [n2]; exact hl
    intro _ w4 _ hl4 s4
    question
    rw [n2] at hl4 s4
    refine ⟨⟨_, ?_, by simpa using s4⟩, trivial⟩
    rw [h3]
    try rw [ok_inj h2]
    simp only [cat]
    rw [framed_eq (n := 2) hl4, ByteArray.size_append]
  · -- cookie
    simp (config := { decide := true }) only [show (44#16#uscalar : Std.U16).val = 44 from rfl, linkBodyE, ite_true, ite_false]
    have hc : core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8)
        h.cookie = ok (match h.cookie with | none => Slice.new Std.U8 | some c => c) := by
      cases h.cookie <;> rfl
    rw [hc, bind_ok]
    apply WP.spec_bind (vector_emit w 2#usize _ hw (by simp) (by simp))
    rintro ⟨r, w1, b1⟩ h1
    simp only [uncurry_apply_pair, WP.spec_ok]
    refine ⟨?_, trivial⟩
    cases hk : h.cookie <;> simp only [hk] at h1 ⊢ <;> first | exact h1 | simpa [Slice.new] using h1
  · -- any other type
    rename_i hn0 hn5 hn10 hn11 hn13 hn43 hn45 hn51 hn44
    simp only [WP.spec_ok]
    refine ⟨⟨ByteArray.empty, ?_, St.refl hw⟩, trivial⟩
    have v : ∀ (k : Std.U16) (n : Nat), k.val = n → n < 2 ^ 16 → t ≠ k → t.val ≠ n := by
      intro k n hk _ hne heq; apply hne; apply UScalar.val_eq_imp; rw [heq, hk]
    unfold linkBodyE
    rw [if_neg (v _ 0 rfl (by decide) hn0), if_neg (v _ 5 rfl (by decide) hn5),
      if_neg (v _ 10 rfl (by decide) hn10), if_neg (v _ 11 rfl (by decide) hn11),
      if_neg (v _ 13 rfl (by decide) hn13), if_neg (v _ 43 rfl (by decide) hn43),
      if_neg (v _ 45 rfl (by decide) hn45), if_neg (v _ 51 rfl (by decide) hn51),
      if_neg (v _ 44 rfl (by decide) hn44)]

set_option maxHeartbeats 1000000 in
/-- `LinkHello::extension`: the type, then the body `linkBodyE` gives it in a two-octet frame. -/
theorem link_ext_spec (h : link.hello.LinkHello) (w : codec.Writer) (t : Std.U16) (hw : WWf w) :
    link.hello.LinkHello.Insts.Tls_clientLinkHelloExtensions.extension h w t ⦃ x =>
      Emit w (linkExtE h t.val) x ∧ True ⦄ := by
  have hQ : OnOk (fun _ : Ret Unit => True) := fun _ _ _ => trivial
  have n2 : (2#usize).val = 2 := by simp
  unfold link.hello.LinkHello.Insts.Tls_clientLinkHelloExtensions.extension linkExtE extE
  refine tot_cat hw (St.refl hw) (Within.all _) (also (u16_emit w _ hw)) (by passes) hQ ?_
  rintro _ w1 _ e1 h1 s1 i1 -
  rw [ByteArray.empty_append] at s1 i1
  question
  refine tot_frame hw s1 (by simp) (by simp) (by rw [n2]; exact i1) (by passes) hQ ?_
  intro a w2 _ ha s2 i2
  question
  refine tot_step hw s2 (link_body_spec w2 t h s2.wf) i2 (by passes) hQ ?_
  rintro _ w3 _ e3 h3 s3 -
  question
  refine tot_end (q := e1) (b := e3) hw s3 (by rw [n2]) (by rw [ha]) (by simp) (by simp) ?_
    (by passes) hQ ?_
  · intro e he
    obtain ⟨_, c, _, hc, _, _⟩ := cat_ok he
    obtain ⟨b, hb, hl, _⟩ := framed_ok (by omega) (by omega) hc
    rw [h3] at hb; rw [← ok_inj hb] at hl; rw [n2]; exact hl
  intro _ w4 _ hl4 s4
  question
  rw [n2] at hl4 s4
  refine ⟨⟨_, ?_, s4⟩, trivial⟩
  rw [h3, framed_eq (n := 2) hl4, ← ok_inj h1]
  simp only [cat, ByteArray.append_assoc]

/-- `write_extensions`: each extension of `order`, in turn. -/
theorem write_extensions_spec (h : link.hello.LinkHello) (w : codec.Writer) (order : Slice Std.U16)
    (hw : WWf w) :
    link.hello.write_extensions link.hello.LinkHello.Insts.Tls_clientLinkHelloExtensions
      link.hello.LinkHello.Insts.CoreMarkerCopy w h order ⦃ x =>
      Emit w (encAll (fun t : Std.U16 => linkExtE h t.val) order.val) x ∧ True ⦄ := by
  unfold link.hello.write_extensions link.hello.write_extensions_loop
  apply WP.spec_bind (Pₘ := fun (s, i, res, _) => match res with
    | .Ok _ => ∃ e, encAll (fun t : Std.U16 => linkExtE h t.val) order.val = .ok e ∧
        St w e { out := s, len := i }
    | .Err _ => ∀ e, encAll (fun t : Std.U16 => linkExtE h t.val) order.val = .ok e →
        room w < e.size)
  · apply loop.spec_decr_nat (fun (s : (codec.Writer → Slice Std.U8) × codec.Writer × Std.Usize ×
        core.result.Result Unit codec.Overflow) => match s.2.2.2 with
          | .Ok _ => order.length - s.2.2.1.val + 1
          | .Err _ => 0)
      (fun s => match s.2.2.2 with
        | .Ok _ => s.2.2.1.val ≤ order.length ∧
            ∃ e, encAll (fun t : Std.U16 => linkExtE h t.val) (order.val.take s.2.2.1.val) = .ok e ∧
              St w e s.2.1
        | .Err _ => ∀ e, encAll (fun t : Std.U16 => linkExtE h t.val) order.val = .ok e →
            room w < e.size)
    · rintro ⟨b, w1, i, res⟩ hs
      simp only [uncurry_apply_pair]
      unfold link.hello.write_extensions_loop.body
      cases res with
      | Err o =>
        simp only [core.result.Result.is_ok, bind_ok, Bool.false_eq_true, ite_false, WP.spec_ok]
        exact hs
      | Ok u =>
        obtain ⟨hi, e, he, hst⟩ := hs
        simp only [core.result.Result.is_ok, bind_ok, ite_true]
        split
        · rename_i hlt
          have hlt' : i.val < order.val.length := by scalar_tac
          have ht : order.val[i.val]? = some order.val[i.val] := List.getElem?_eq_getElem hlt'
          simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.get, core.option.OptionShared0T.copied, bind_ok,
            Slice.getElem?_Usize_eq, ht, Option.map_some, core.option.Option.unwrap_or_default]
          obtain ⟨t, htdef⟩ : ∃ t, t = order.val[i.val] := ⟨_, rfl⟩
          rw [← htdef]
          apply WP.spec_bind (link_ext_spec h w1 t hst.wf)
          rintro ⟨r, w2, b2⟩ ⟨hem, -⟩
          simp only [uncurry_apply_pair]
          step as ⟨i2, hi2⟩
          have htk : order.val.take i2.val = order.val.take i.val ++ [t] := by
            rw [hi2, List.take_succ_eq_append_getElem hlt', ← htdef]
          refine ⟨?_, ?_⟩
          · cases r with
            | Ok u' =>
              obtain ⟨e2, he2, hst2⟩ := hem
              refine ⟨by simp only [Slice.length]; omega, e ++ e2, ?_, hst.trans hst2⟩
              rw [htk, encAll_snoc, he]; simp only; rw [he2]
            | Err o =>
              intro f hf
              obtain ⟨a, ha, hle⟩ := encAll_take _ order.val i2.val hf
              rw [htk, encAll_snoc, he] at ha
              simp only at ha
              cases he2 : linkExtE h t.val with
              | error d => rw [he2] at ha; simp at ha
              | ok e2 =>
                rw [he2] at ha
                simp only [Except.ok.injEq] at ha
                have h1 := hem e2 he2
                have h2 : room w1 + e.size = room w := hst.room hw
                rw [← ha, ByteArray.size_append] at hle
                omega
          · have hl : order.length = order.val.length := rfl
            cases r <;> simp only <;> omega
        · rename_i hge
          simp only [WP.spec_ok]
          refine ⟨e, ?_, hst⟩
          rw [← he, List.take_of_length_le (by scalar_tac)]
    · exact ⟨Nat.zero_le _, ByteArray.empty, rfl, St.refl hw⟩
  · rintro ⟨s, i, res, b⟩ hs
    show ok _ ⦃ _ ⦄
    rw [WP.spec_ok]
    refine ⟨?_, trivial⟩
    unfold Emit
    cases res <;> exact hs

/-! ## The order of the extensions -/

/-- Swapping two adjacent entries permutes a list. -/
theorem adj_swap_perm {α : Type} : ∀ (l : List α) (j : Nat) (hj : j + 1 < l.length),
    ((l.set j l[j + 1]).set (j + 1) l[j]).Perm l
  | a :: b :: t, 0, _ => by simp; exact List.Perm.swap a b t
  | a :: t, j + 1, hj => by
    have := adj_swap_perm t j (by simp at hj; omega)
    simpa [List.set_cons_succ] using this.cons a

/-- Swapping two adjacent entries below `n` keeps what lies from `n` on. -/
theorem adj_swap_drop {α : Type} (l : List α) (j n : Nat) (hj : j + 1 < n) (x y : α) :
    ((l.set j x).set (j + 1) y).drop n = l.drop n := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_drop, List.getElem?_set]
  split <;> split <;> first | omega | simp_all <;> omega

theorem swap_val {α : Type} [Inhabited α] (s : Slice α) (a b : Std.Usize)
    (ha : a.val < s.length) (hb : b.val < s.length) :
    core.slice.Slice.swap s a b ⦃ s' =>
      s'.val = (s.val.set a.val s.val[b.val]!).set b.val s.val[a.val]! ⦄ := by
  simp only [core.slice.Slice.swap]
  apply WP.spec_bind (Slice.index_usize_spec s a ha); intro av hav
  apply WP.spec_bind (Slice.index_usize_spec s b hb); intro bv hbv
  apply WP.spec_bind (Slice.update_spec s a bv ha); intro s1 hs1
  have hlen1 : b.val < s1.length := by rw [hs1, Slice.set_length]; exact hb
  apply WP.spec_mono (Slice.update_spec s1 b av hlen1); intro s' hs'
  subst hav hbv hs1 hs'
  have ha' : a.val < s.val.length := ha
  have hb' : b.val < s.val.length := hb
  simp only [Slice.set_val_eq, getElem!_pos s.val a.val ha', getElem!_pos s.val b.val hb']

/-- An adjacent swap of `swap(j - 1, j)` below `n`: the array stays a permutation, and its entries
from `n` on stay. -/
def Shuffled (o0 o : List Std.U16) (n : Nat) : Prop := o.Perm o0 ∧ o.drop n = o0.drop n

theorem Shuffled.adj {o0 : List Std.U16} {l : List Std.U16} {n j : Nat} (h : Shuffled o0 l n)
    (hj : j + 1 < n) (hl : n ≤ l.length) :
    Shuffled o0 ((l.set j l[j + 1]!).set (j + 1) l[j]!) n := by
  have h1 : j + 1 < l.length := by omega
  have e1 : l[j + 1]! = l[j + 1] := getElem!_pos l (j + 1) h1
  have e0 : l[j]! = l[j] := getElem!_pos l j (by omega)
  rw [e1, e0]
  exact ⟨(adj_swap_perm l j h1).trans h.1, (adj_swap_drop l j n hj _ _).trans h.2⟩

theorem u32_shl_ok (x : Std.U32) (y : Std.I32) (h0 : 0 ≤ y.val) (h1 : y.val < 32) :
    (x <<< y) ⦃ _ => True ⦄ :=
  WP.spec_mono (U32.ShiftLeft_IScalar_spec x y h0 h1) (fun _ _ => trivial)

theorem u32_shr_ok (x : Std.U32) (y : Std.I32) (h0 : 0 ≤ y.val) (h1 : y.val < 32) :
    (x >>> y) ⦃ _ => True ⦄ :=
  WP.spec_mono (U32.ShiftRight_IScalar_spec x y h0 h1) (fun _ _ => trivial)

theorem order_hash_ok (x : Std.U32) : link.hello.order_hash x ⦃ _ => True ⦄ := by
  unfold link.hello.order_hash
  simp only [lift, bind_ok]
  apply WP.spec_bind (u32_shl_ok _ 12#i32 (by scalar_tac) (by scalar_tac)); intro _ _
  try simp only [bind_ok]
  apply WP.spec_bind (u32_shr_ok _ 19#i32 (by scalar_tac) (by scalar_tac)); intro _ _
  try simp only [bind_ok]
  apply WP.spec_bind (u32_shl_ok _ 5#i32 (by scalar_tac) (by scalar_tac)); intro _ _
  try simp only [bind_ok]
  apply WP.spec_bind (u32_shl_ok _ 9#i32 (by scalar_tac) (by scalar_tac)); intro _ _
  try simp only [bind_ok]
  apply WP.spec_bind (u32_shl_ok _ 3#i32 (by scalar_tac) (by scalar_tac)); intro _ _
  try simp only [bind_ok]
  apply WP.spec_bind (u32_shr_ok _ 16#i32 (by scalar_tac) (by scalar_tac)); intro _ _
  simp only [WP.spec_ok]

theorem order_key_ok (seed t : Std.U16) : link.hello.order_key seed t ⦃ _ => True ⦄ := by
  unfold link.hello.order_key
  simp only [lift, bind_ok]
  apply WP.spec_bind (u32_shl_ok _ 16#i32 (by scalar_tac) (by scalar_tac)); intro _ _
  try simp only [bind_ok]
  exact order_hash_ok _

theorem descending_ok (keys : Array Std.U32 10#usize) (j : Std.Usize) (hj : 0 < j.val) :
    ∃ b, link.hello.descending keys j = ok b := by
  unfold link.hello.descending
  simp only [lift, bind_ok]
  obtain ⟨i, hi, -⟩ := ChecksP.ok_of_spec (m := j - 1#usize) (P := fun _ => True) (by step*)
  rw [hi, bind_ok]
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, bind_ok]
  split <;> try exact ⟨_, rfl⟩
  split <;> try exact ⟨_, rfl⟩

theorem sort_keys_ok (order : Array Std.U16 10#usize) (n : Std.Usize) (seed : Std.U16)
    (keys : Array Std.U32 10#usize) (i : Std.Usize) (hi : i.val ≤ n.val) (hn : n.val ≤ 10) :
    link.hello.sort_by_key_loop0 order n seed keys i ⦃ _ => True ⦄ := by
  unfold link.hello.sort_by_key_loop0
  apply loop.spec_decr_nat (fun (s : Array Std.U32 10#usize × Std.Usize) => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val)
  · rintro ⟨k, j⟩ hj
    dsimp only at hj ⊢
    unfold link.hello.sort_by_key_loop0.body
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      simp only [lift, bind_ok, Array.to_slice_mut, core.slice.Slice.get_mut,
        core.slice.Slice.get, core.slice.index.Usize.get_mut, core.slice.index.Usize.get,
        uncurry_apply_pair]
      have tail : ∀ (k1 : Array Std.U32 10#usize),
          (do let i1 ← j + 1#usize
              ok (ControlFlow.cont (k1, i1) : ControlFlow (Array Std.U32 10#usize × Std.Usize)
                (Array Std.U32 10#usize))) ⦃ r =>
            match r with
            | .done _ => True
            | .cont x' => x'.2.val ≤ n.val ∧ n.val - x'.2.val < n.val - j.val ⦄ := by
        intro k1
        step as ⟨i1, hi1⟩
        (try dsimp only); (try simp only [WP.spec_ok]); omega
      have tail2 : ∀ (m : Result (Array Std.U32 10#usize)), m ⦃ _ => True ⦄ →
          (do let keys1 ← m
              let i1 ← j + 1#usize
              ok (ControlFlow.cont (keys1, i1) : ControlFlow (Array Std.U32 10#usize × Std.Usize)
                (Array Std.U32 10#usize))) ⦃ r =>
            match r with
            | .done _ => True
            | .cont x' => x'.2.val ≤ n.val ∧ n.val - x'.2.val < n.val - j.val ⦄ := by
        intro m hm
        apply WP.spec_bind hm
        intro k1 _
        exact tail k1
      split <;> (try simp only [uncurry_apply_pair]) <;> (try split) <;>
        refine WP.spec_bind (Pₘ := fun _ => True) ?_ (fun k1 _ => ?_) <;>
        first
        | (step as ⟨i1, hi1⟩; (try dsimp only); (try simp only [WP.spec_ok]); omega)
        | simp only [WP.spec_ok]
        | (apply WP.spec_bind (order_key_ok seed _); intro _ _; simp only [WP.spec_ok])
    · simp only [WP.spec_ok]
  · exact hi

/-- The inner loop of `sort_by_key`: it moves an entry down by adjacent swaps below `n`. -/
theorem sort_inner_spec (o0 : List Std.U16) (n : Std.Usize) (hn : n.val ≤ 10)
    (order : Array Std.U16 10#usize) (keys : Array Std.U32 10#usize) (j : Std.Usize)
    (hj : j.val < n.val) (ho : Shuffled o0 order.val n.val) :
    link.hello.sort_by_key_loop1_loop0 order keys j ⦃ r => Shuffled o0 r.1.val n.val ⦄ := by
  unfold link.hello.sort_by_key_loop1_loop0
  apply loop.spec_decr_nat
    (fun (s : Array Std.U16 10#usize × Array Std.U32 10#usize × Std.Usize) => s.2.2.val)
    (fun s => s.2.2.val < n.val ∧ Shuffled o0 s.1.val n.val)
  · rintro ⟨o, k, i⟩ ⟨hi, hs⟩
    dsimp only at hi hs ⊢
    unfold link.hello.sort_by_key_loop1_loop0.body
    split
    · rename_i hpos
      have hpos' : 0 < i.val := by scalar_tac
      obtain ⟨b, hb⟩ := descending_ok k i hpos'
      rw [hb, bind_ok]
      split
      · simp only [lift, bind_ok, Array.to_slice_mut]
        step as ⟨i1, hi1⟩
        have hl : o.val.length = 10 := o.property
        have hkl : k.val.length = 10 := k.property
        have hi1' : i1.val + 1 = i.val := by scalar_tac
        have hn10 : n.val ≤ 10 := hn
        have b1 : i1.val < 10 := by scalar_tac
        have b2 : i.val < 10 := by scalar_tac
        apply WP.spec_bind (swap_val (Array.to_slice k) i1 i
          (by simp only [Slice.length, Array.val_to_slice]; omega)
          (by simp only [Slice.length, Array.val_to_slice]; omega))
        intro s1 hs1
        apply WP.spec_bind (swap_val (Array.to_slice o) i1 i
          (by simp only [Slice.length, Array.val_to_slice]; omega)
          (by simp only [Slice.length, Array.val_to_slice]; omega))
        intro s3 hs3
        have hsl : s3.val.length = 10 := by
          rw [hs3]; simp only [List.length_set, Array.val_to_slice]; exact hl
        try dsimp only
        rw [WP.spec_ok]
        dsimp only
        have hi1n : i1.val < n.val := by scalar_tac
        have hi1i : i1.val < i.val := by scalar_tac
        refine ⟨hi1n, ?_, hi1i⟩
        rw [Array.from_slice_val _ _ hsl, hs3]
        have e : i.val = i1.val + 1 := by omega
        simp only [Array.val_to_slice]
        rw [e]
        exact hs.adj (by omega) (by rw [hl]; omega)
      · simp only [WP.spec_ok]; exact hs
    · simp only [WP.spec_ok]; exact hs
  · exact ⟨hj, ho⟩

theorem sort_outer_spec (o0 : List Std.U16) (n : Std.Usize) (hn : n.val ≤ 10)
    (order : Array Std.U16 10#usize) (keys : Array Std.U32 10#usize) (i : Std.Usize)
    (ho : Shuffled o0 order.val n.val) :
    link.hello.sort_by_key_loop1 order n keys i ⦃ r => Shuffled o0 r.val n.val ⦄ := by
  unfold link.hello.sort_by_key_loop1
  apply loop.spec_decr_nat
    (fun (s : Array Std.U16 10#usize × Array Std.U32 10#usize × Std.Usize) => n.val - s.2.2.val)
    (fun s => Shuffled o0 s.1.val n.val)
  · rintro ⟨o, k, j⟩ hs
    dsimp only
    unfold link.hello.sort_by_key_loop1.body
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      apply WP.spec_bind (sort_inner_spec o0 n hn o k j hlt' hs)
      rintro ⟨o', k'⟩ hs'
      step as ⟨j1, hj1⟩
      try simp only [WP.spec_ok]
      exact ⟨hs', by omega⟩
    · simp only [WP.spec_ok]; exact hs
  · exact ho

theorem sort_by_key_spec (order : Array Std.U16 10#usize) (n : Std.Usize) (seed : Std.U16)
    (hn : n.val ≤ 10) :
    link.hello.sort_by_key order n seed ⦃ r => Shuffled order.val r.val n.val ⦄ := by
  unfold link.hello.sort_by_key
  apply WP.spec_bind (sort_keys_ok order n seed _ 0#usize (by scalar_tac) hn)
  intro keys _
  exact sort_outer_spec order.val n hn order keys 1#usize ⟨List.Perm.refl _, rfl⟩

theorem extensions_val : link.hello.EXTENSIONS.val.map (·.val) = linkTypes := by
  simp [link.hello.EXTENSIONS, linkTypes, messages.extension_type.SERVER_NAME,
    messages.extension_type.STATUS_REQUEST, messages.extension_type.SUPPORTED_GROUPS,
    tls12.messages.EC_POINT_FORMATS, messages.extension_type.SIGNATURE_ALGORITHMS,
    tls12.messages.EXTENDED_MASTER_SECRET, messages.extension_type.SUPPORTED_VERSIONS,
    messages.extension_type.PSK_KEY_EXCHANGE_MODES, messages.extension_type.KEY_SHARE]

theorem Shuffled.take_perm {o0 o : List Std.U16} {n : Nat} (h : Shuffled o0 o n) :
    (o.take n).Perm (o0.take n) := by
  have h1 := h.1
  rw [← List.take_append_drop n o, ← List.take_append_drop n o0, h.2] at h1
  exact List.perm_append_right_iff _ |>.mp h1

theorem order_fin {A o : List Std.U16} {l : List Nat} {k : Nat}
    (hA : (A.take k).map (·.val) = l) (ho : Shuffled A o k) :
    ((o.take k).map (·.val)).Perm l := by
  rw [← hA]; exact ho.take_perm.map _

/-- `extension_order`: the first `n` entries are the extensions of `linkBase`, in some order. -/
theorem extension_order_spec (seed : Std.U16) (cookie : Bool) :
    link.hello.extension_order seed cookie ⦃ r =>
      r.2.val = (linkBase cookie).length ∧
      ((r.1.val.take r.2.val).map (·.val)).Perm (linkBase cookie) ⦄ := by
  have hel : link.hello.EXTENSIONS.val.length = 9 := link.hello.EXTENSIONS.property
  have hev := extensions_val
  have hlen9 : (Slice.len (Array.to_slice link.hello.EXTENSIONS)).val = 9 := by
    simp [Array.to_slice, Slice.len_val, Slice.length, hel]
  unfold link.hello.extension_order
  simp only [lift, bind_ok, Array.to_slice_mut]
  apply WP.spec_bind (PrfP.copy_prefix_spec core.marker.CopyU16 _ _)
  rintro ⟨c, s2⟩ ⟨hc, hs2⟩
  have hs2' : s2.val = link.hello.EXTENSIONS.val ++ [0#u16] := by
    simp only [Array.val_to_slice, Slice.from_val, Array.repeat_val, Slice.length,
      List.length_replicate, hel] at hc hs2
    rw [hs2, hc]
    simp [hel]
  have hl2 : s2.val.length = 10 := by rw [hs2', List.length_append, hel]; rfl
  have hv2 : (Array.from_slice (Array.repeat 10#usize 0#u16) s2).val = s2.val :=
    Array.from_slice_val _ _ hl2
  cases cookie
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (sort_by_key_spec _ _ seed (by omega))
    intro o ho
    simp only [WP.spec_ok]
    rw [hlen9] at ho ⊢
    refine ⟨by simp [linkBase, linkTypes], order_fin ?_ ho⟩
    rw [hv2, hs2', List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      hev]
    simp [linkBase]
  · simp only [↓reduceIte, bind_ok, core.slice.Slice.get_mut,
      core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get_mut, uncurry_apply_pair]
    have h9 : (Array.to_slice (Array.from_slice (Array.repeat 10#usize 0#u16) s2))[
        Slice.len (Array.to_slice link.hello.EXTENSIONS)]? = some 0#u16 := by
      rw [Slice.getElem?_Usize_eq, hlen9]
      simp [Array.to_slice, hv2, hs2', hel]
    rw [h9]
    simp only
    unfold link.hello.MAX_LINK_EXTENSIONS
    simp only [lift, bind_ok]
    step as ⟨n1, hn1⟩
    have hn1' : n1.val = 10 := by
      have : (Slice.len (Array.to_slice link.hello.EXTENSIONS)).val = 9 := hlen9
      omega
    apply WP.spec_bind (sort_by_key_spec _ n1 seed (by omega))
    intro o ho
    simp only [WP.spec_ok]
    rw [hn1'] at ho ⊢
    refine ⟨by simp [linkBase, linkTypes], order_fin ?_ ho⟩
    have hset : (Slice.set_opt (Array.to_slice (Array.from_slice (Array.repeat 10#usize 0#u16) s2))
        (Slice.len (Array.to_slice link.hello.EXTENSIONS))
        (some messages.extension_type.COOKIE)).val =
        link.hello.EXTENSIONS.val ++ [messages.extension_type.COOKIE] := by
      simp only [Slice.set_opt_val_eq, Array.to_slice, hv2, hs2', hlen9]
      simp [link.hello.EXTENSIONS, List.set_opt]
    have hsl : (Slice.set_opt (Array.to_slice (Array.from_slice (Array.repeat 10#usize 0#u16) s2))
        (Slice.len (Array.to_slice link.hello.EXTENSIONS))
        (some messages.extension_type.COOKIE)).val.length = 10 := by
      rw [hset, List.length_append, hel]; rfl
    rw [Array.from_slice_val _ _ hsl, hset, List.take_of_length_le (by simp [hel]),
      List.map_append, hev]
    simp [linkBase, messages.extension_type.COOKIE]

/-! ## The order, exactly

`sort_by_key` is an insertion sort by `order_key`: each entry in turn moves left past every entry
of a larger key, so equal keys keep their order. -/

/-- The key `sort_by_key` gives the type `t`. -/
def keyOf (seed t : Std.U16) : Nat :=
  match (link.hello.order_key seed t).match with
  | .ok v => v.val
  | _ => 0

/-- Insertion into a reversed sorted prefix: `x` passes every entry of a larger key. -/
def bubbleRev (key : Std.U16 → Nat) : List Std.U16 → Std.U16 → List Std.U16
  | [], x => [x]
  | y :: r, x => if key x < key y then y :: bubbleRev key r x else x :: y :: r

/-- `x` placed at the end of `l`, then moved left past every entry of a larger key. -/
def bubble (key : Std.U16 → Nat) (l : List Std.U16) (x : Std.U16) : List Std.U16 :=
  (bubbleRev key l.reverse x).reverse

/-- Insertion sort, left to right. -/
def insSort (key : Std.U16 → Nat) (l : List Std.U16) : List Std.U16 := l.foldl (bubble key) []

theorem insSort_snoc (key : Std.U16 → Nat) (l : List Std.U16) (x : Std.U16) :
    insSort key (l ++ [x]) = bubble key (insSort key l) x := by
  simp [insSort, List.foldl_append]

theorem bubbleRev_ins (key : Std.U16 → Nat) :
    ∀ (r : List Std.U16) (x : Std.U16), ∃ m ≤ r.length, bubbleRev key r x = r.take m ++ x :: r.drop m
  | [], x => ⟨0, le_refl _, rfl⟩
  | y :: r, x => by
    unfold bubbleRev
    split
    · obtain ⟨m, hm, h⟩ := bubbleRev_ins key r x
      exact ⟨m + 1, by simp; omega, by rw [h]; rfl⟩
    · exact ⟨0, Nat.zero_le _, rfl⟩

/-- Insertion puts `x` somewhere in `l` and keeps the rest in order. -/
theorem bubble_ins (key : Std.U16 → Nat) (l : List Std.U16) (x : Std.U16) :
    ∃ k ≤ l.length, bubble key l x = l.take k ++ x :: l.drop k := by
  obtain ⟨m, hm, h⟩ := bubbleRev_ins key l.reverse x
  rw [List.length_reverse] at hm
  refine ⟨l.length - m, by omega, ?_⟩
  unfold bubble
  rw [h, List.reverse_append, List.reverse_cons, List.take_reverse, List.drop_reverse,
    List.reverse_reverse, List.reverse_reverse]
  simp

theorem bubble_snoc_lt (key : Std.U16 → Nat) (A : List Std.U16) (y x : Std.U16)
    (h : key x < key y) : bubble key (A ++ [y]) x = bubble key A x ++ [y] := by
  simp [bubble, bubbleRev, h]

theorem bubble_snoc_ge (key : Std.U16 → Nat) (A : List Std.U16) (y x : Std.U16)
    (h : ¬ key x < key y) : bubble key (A ++ [y]) x = A ++ [y, x] := by
  simp [bubble, bubbleRev, h]

theorem bubble_nil (key : Std.U16 → Nat) (x : Std.U16) : bubble key [] x = [x] := rfl

theorem bubble_length (key : Std.U16 → Nat) (l : List Std.U16) (x : Std.U16) :
    (bubble key l x).length = l.length + 1 := by
  obtain ⟨k, hk, h⟩ := bubble_ins key l x
  rw [h]; simp; omega

theorem insSort_length (key : Std.U16 → Nat) (l : List Std.U16) :
    (insSort key l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => rw [insSort_snoc, bubble_length, ih]; simp

theorem order_key_val (seed t : Std.U16) :
    ∃ v, link.hello.order_key seed t = ok v ∧ v.val = keyOf seed t := by
  obtain ⟨v, hv, -⟩ := ChecksP.ok_of_spec (order_key_ok seed t)
  exact ⟨v, hv, by simp only [keyOf, hv, Result.match.ok]⟩

/-- The keys align with the order below `n`. -/
def Aligned (seed : Std.U16) (n : Nat) (ol : List Std.U16) (kl : List Std.U32) : Prop :=
  ∀ m < n, (kl[m]!).val = keyOf seed ol[m]!

theorem swap_mid {α : Type} (A R : List α) (y x : α) :
    ((A ++ y :: x :: R).set A.length x).set (A.length + 1) y = A ++ x :: y :: R := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

theorem gt_u32 (a b : Std.U32) :
    core.cmp.impls.PartialOrdShared.gt core.cmp.PartialOrdU32 a b = ok (decide (b < a)) := by
  simp [core.cmp.impls.PartialOrdShared.gt, core.cmp.PartialOrdU32,
    core.cmp.impls.PartialOrdU32.gt, liftFun2]

theorem get!_mid {α : Type} [Inhabited α] (A R : List α) (x : α) : (A ++ x :: R)[A.length]! = x := by
  rw [getElem!_pos (A ++ x :: R) A.length (by simp)]; simp

theorem descending_val (keys : Array Std.U32 10#usize) (j : Std.Usize) (hj : 0 < j.val)
    (hj' : j.val < 10) :
    link.hello.descending keys j =
      ok (decide ((keys.val[j.val]!).val < (keys.val[j.val - 1]!).val)) := by
  have hl : keys.val.length = 10 := keys.property
  have e1 : keys.val[j.val - 1]! = keys.val[j.val - 1] := getElem!_pos keys.val (j.val - 1) (by omega)
  have e0 : keys.val[j.val]! = keys.val[j.val] := getElem!_pos keys.val j.val (by omega)
  rw [e0, e1]
  unfold link.hello.descending
  simp only [lift, bind_ok]
  obtain ⟨i, hi, hiv⟩ := ChecksP.ok_of_spec (m := j - 1#usize) (P := fun i => i.val = j.val - 1)
    (by step*)
  rw [hi, bind_ok]
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq, Array.val_to_slice, hiv]
  simp only [gt_u32, List.getElem?_eq_getElem (show j.val - 1 < keys.val.length by omega),
    List.getElem?_eq_getElem (show j.val < keys.val.length by omega), Option.getD_some]
  rfl

theorem set_opt_some {α : Type} : ∀ (l : List α) (i : Nat) (v : α), l.set_opt i (some v) = l.set i v
  | [], _, _ => rfl
  | _ :: _, 0, _ => by simp [List.set_opt]
  | _ :: tl, i + 1, v => by simp [List.set_opt, set_opt_some tl i v]

theorem from_set_opt {α : Type} (a : Array α 10#usize) (j : Std.Usize) (v : α) :
    (Array.from_slice a (Slice.set_opt (Array.to_slice a) j (some v))).val = a.val.set j.val v := by
  have hl : a.val.length = 10 := a.property
  rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, Array.val_to_slice, hl]),
    Slice.set_opt_val_eq, Array.val_to_slice, set_opt_some]

theorem slice_get_at {α : Type} [Inhabited α] (a : Array α 10#usize) (j : Std.Usize) (hj : j.val < 10) :
    (Array.to_slice a)[j]? = some a.val[j.val]! := by
  have hl : a.val.length = 10 := a.property
  have e : a.val[j.val]! = a.val[j.val] := getElem!_pos a.val j.val (by omega)
  rw [Slice.getElem?_Usize_eq, Array.val_to_slice, List.getElem?_eq_getElem (by omega), e]

/-- `sort_by_key`'s first loop: the key of each entry below `n`. -/
theorem sort_keys_spec (order : Array Std.U16 10#usize) (n : Std.Usize) (seed : Std.U16)
    (keys : Array Std.U32 10#usize) (i : Std.Usize) (hi : i.val ≤ n.val) (hn : n.val ≤ 10)
    (ha : Aligned seed i.val order.val keys.val) :
    link.hello.sort_by_key_loop0 order n seed keys i ⦃ r => Aligned seed n.val order.val r.val ⦄ := by
  unfold link.hello.sort_by_key_loop0
  apply loop.spec_decr_nat (fun (s : Array Std.U32 10#usize × Std.Usize) => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ Aligned seed s.2.val order.val s.1.val)
  · rintro ⟨k, j⟩ ⟨hj, hak⟩
    dsimp only at hj hak ⊢
    unfold link.hello.sort_by_key_loop0.body
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      simp only [lift, bind_ok, Array.to_slice_mut, core.slice.Slice.get_mut,
        core.slice.Slice.get, core.slice.index.Usize.get_mut, core.slice.index.Usize.get,
        uncurry_apply_pair]
      have g1 := slice_get_at k j (by omega)
      have g2 := slice_get_at order j (by omega)
      simp only [g1, g2]
      obtain ⟨v, hv, hvv⟩ := order_key_val seed order.val[j.val]!
      simp only [hv, bind_ok]
      step as ⟨j1, hj1⟩
      try simp only [WP.spec_ok]
      refine ⟨by omega, ?_, by omega⟩
      intro m hm
      have hkl : k.val.length = 10 := k.property
      rw [from_set_opt]
      by_cases hmj : m = j.val
      · subst hmj
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]; exact hvv
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (Ne.symm hmj),
          ← getElem!_pos k.val m (by omega)]
        exact hak m (by omega)
    · rename_i hge
      have : n.val ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      intro m hm; exact hak m (by omega)
  · exact ⟨hi, ha⟩

theorem swap_lists {α : Type} [Inhabited α] (l : List α) (a b : Nat) (ha : a < l.length)
    (hb : b < l.length) (m : Nat) (hm : m < l.length) :
    ((l.set a l[b]!).set b l[a]!)[m]! = l[if m = b then a else if m = a then b else m]! := by
  rw [getElem!_pos _ _ (by simp; omega)]
  by_cases h1 : m = b
  · subst h1; simp [getElem!_pos l a ha]
  · rw [List.getElem_set_ne (Ne.symm h1)]
    by_cases h2 : m = a
    · subst h2; simp [h1, getElem!_pos l b hb]
    · rw [List.getElem_set_ne (Ne.symm h2)]; simp [h1, h2, getElem!_pos l m hm]

theorem aligned_swap {seed : Std.U16} {n : Nat} {ol : List Std.U16} {kl : List Std.U32}
    (h : Aligned seed n ol kl) (hol : n ≤ ol.length) (hkl : n ≤ kl.length) {a b : Nat}
    (ha : a < n) (hb : b < n) :
    Aligned seed n ((ol.set a ol[b]!).set b ol[a]!) ((kl.set a kl[b]!).set b kl[a]!) := by
  intro m hm
  rw [swap_lists ol a b (by omega) (by omega) m (by omega),
    swap_lists kl a b (by omega) (by omega) m (by omega)]
  apply h
  split_ifs <;> omega

/-- `sort_by_key`'s inner loop: the entry `x` at `j` moves left past every larger key. -/
theorem inner_eq_spec (seed : Std.U16) (n : Std.Usize) (hn : n.val ≤ 10) (i : Nat) (hi : i < n.val)
    (x : Std.U16) (T D : List Std.U16)
    (order : Array Std.U16 10#usize) (keys : Array Std.U32 10#usize) (j : Std.Usize)
    (hj : j.val ≤ i) (ha : Aligned seed n.val order.val keys.val)
    (hs : ∃ A B, order.val = A ++ x :: (B ++ D) ∧ A.length = j.val ∧
      bubble (keyOf seed) A x ++ B = T) :
    link.hello.sort_by_key_loop1_loop0 order keys j ⦃ r =>
      Aligned seed n.val r.1.val r.2.val ∧ r.1.val = T ++ D ⦄ := by
  unfold link.hello.sort_by_key_loop1_loop0
  apply loop.spec_decr_nat
    (fun (s : Array Std.U16 10#usize × Array Std.U32 10#usize × Std.Usize) => s.2.2.val)
    (fun s => s.2.2.val ≤ i ∧ Aligned seed n.val s.1.val s.2.1.val ∧
      ∃ A B, s.1.val = A ++ x :: (B ++ D) ∧ A.length = s.2.2.val ∧
        bubble (keyOf seed) A x ++ B = T)
  · rintro ⟨o, k, j⟩ ⟨hj, hak, A, B, ho, hA, hT⟩
    dsimp only at hj hak ho hA ⊢
    have hl : o.val.length = 10 := o.property
    have hkl : k.val.length = 10 := k.property
    have hxj : o.val[j.val]! = x := by rw [ho, ← hA, get!_mid]
    unfold link.hello.sort_by_key_loop1_loop0.body
    split
    · rename_i hpos
      have hpos' : 0 < j.val := by scalar_tac
      obtain ⟨A', y, rfl⟩ : ∃ A' y, A = A' ++ [y] := by
        refine ⟨A.dropLast, A.getLast (by intro h; rw [h] at hA; simp at hA; omega), ?_⟩
        exact (List.dropLast_append_getLast _).symm
      have hA' : A'.length + 1 = j.val := by simp at hA; omega
      have hyj : o.val[j.val - 1]! = y := by
        rw [ho, show j.val - 1 = A'.length by omega, List.append_assoc, List.singleton_append,
          get!_mid]
      have hkx : (k.val[j.val]!).val = keyOf seed x := by rw [hak _ (by omega), hxj]
      have hky : (k.val[j.val - 1]!).val = keyOf seed y := by rw [hak _ (by omega), hyj]
      rw [descending_val k j hpos' (by omega), bind_ok, hkx, hky]
      by_cases hlt : keyOf seed x < keyOf seed y
      · simp only [hlt, decide_true, ↓reduceIte, lift, bind_ok, Array.to_slice_mut,
          uncurry_apply_pair]
        step as ⟨i1, hi1⟩
        apply WP.spec_bind (swap_val (Array.to_slice k) i1 j
          (by simp only [Slice.length, Array.val_to_slice]; omega)
          (by simp only [Slice.length, Array.val_to_slice]; omega))
        intro s1 hs1
        apply WP.spec_bind (swap_val (Array.to_slice o) i1 j
          (by simp only [Slice.length, Array.val_to_slice]; omega)
          (by simp only [Slice.length, Array.val_to_slice]; omega))
        intro s3 hs3
        have hsl : s3.val.length = 10 := by
          rw [hs3]; simp only [List.length_set, Array.val_to_slice]; exact hl
        have hsl1 : s1.val.length = 10 := by
          rw [hs1]; simp only [List.length_set, Array.val_to_slice]; exact hkl
        simp only [WP.spec_ok]
        rw [Array.val_to_slice] at hs1 hs3
        have hi1v : i1.val = j.val - 1 := by scalar_tac
        rw [hi1v] at hs1 hs3
        refine ⟨?_, ?_, ⟨A', y :: B, ?_, ?_, ?_⟩, ?_⟩
        · show i1.val ≤ i; omega
        · rw [Array.from_slice_val _ _ hsl, Array.from_slice_val _ _ hsl1, hs1, hs3]
          exact aligned_swap hak (by omega) (by omega) (by omega) (by omega)
        · rw [Array.from_slice_val _ _ hsl, hs3, hxj, hyj, ho]
          have e : j.val - 1 = A'.length := by omega
          rw [e, show j.val = A'.length + 1 by omega]
          simpa using swap_mid A' (B ++ D) y x
        · show A'.length = i1.val; omega
        · rw [← hT, bubble_snoc_lt _ _ _ _ hlt]; simp
        · show i1.val < j.val; omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨hak, ?_⟩
        rw [ho, ← hT, bubble_snoc_ge _ _ _ _ hlt]; simp
    · rename_i hz
      have hj0 : j.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hak, ?_⟩
      have : A = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      rw [ho, ← hT, bubble_nil]; simp
  · exact ⟨hj, ha, hs⟩

/-- `sort_by_key`'s outer loop: the entries below `min i n` are sorted, the rest as given. -/
theorem outer_eq_spec (seed : Std.U16) (n : Std.Usize) (hn : n.val ≤ 10) (inp : List Std.U16)
    (order : Array Std.U16 10#usize) (keys : Array Std.U32 10#usize) (i : Std.Usize)
    (hi : 1 ≤ i.val) (ha : Aligned seed n.val order.val keys.val)
    (ho : order.val = insSort (keyOf seed) (inp.take (min i.val n.val)) ++ inp.drop (min i.val n.val)) :
    link.hello.sort_by_key_loop1 order n keys i ⦃ r =>
      r.val = insSort (keyOf seed) (inp.take n.val) ++ inp.drop n.val ⦄ := by
  unfold link.hello.sort_by_key_loop1
  apply loop.spec_decr_nat
    (fun (s : Array Std.U16 10#usize × Array Std.U32 10#usize × Std.Usize) => n.val - s.2.2.val)
    (fun s => 1 ≤ s.2.2.val ∧ Aligned seed n.val s.1.val s.2.1.val ∧
      s.1.val = insSort (keyOf seed) (inp.take (min s.2.2.val n.val)) ++
        inp.drop (min s.2.2.val n.val))
  · rintro ⟨o, k, j⟩ ⟨hj, hak, hoj⟩
    dsimp only at hj hak hoj ⊢
    unfold link.hello.sort_by_key_loop1.body
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      have hmin : min j.val n.val = j.val := by omega
      rw [hmin] at hoj
      have hl : o.val.length = 10 := o.property
      have hinp : j.val < inp.length := by
        have := congrArg List.length hoj
        rw [List.length_append, insSort_length, List.length_take, List.length_drop] at this
        omega
      have hsplit : inp.drop j.val = inp[j.val] :: inp.drop (j.val + 1) :=
        List.drop_eq_getElem_cons hinp
      apply WP.spec_bind (inner_eq_spec seed n hn j.val hlt' inp[j.val]
        (bubble (keyOf seed) (insSort (keyOf seed) (inp.take j.val)) inp[j.val])
        (inp.drop (j.val + 1)) o k j (le_refl _) hak
        ⟨insSort (keyOf seed) (inp.take j.val), [], by rw [hoj, hsplit]; simp,
          by rw [insSort_length, List.length_take]; omega, by simp⟩)
      rintro ⟨o', k'⟩ ⟨hak', ho'⟩
      step as ⟨j1, hj1⟩
      try simp only [WP.spec_ok]
      refine ⟨by omega, hak', ?_, by omega⟩
      have hmin1 : min j1.val n.val = j.val + 1 := by omega
      rw [hmin1, ho', List.take_succ_eq_append_getElem hinp, insSort_snoc]
    · rename_i hge
      have : n.val ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hoj, show min j.val n.val = n.val by omega]
  · exact ⟨hi, ha, ho⟩

theorem sort_by_key_eq (order : Array Std.U16 10#usize) (n : Std.Usize) (seed : Std.U16)
    (hn : n.val ≤ 10) :
    link.hello.sort_by_key order n seed ⦃ r =>
      r.val = insSort (keyOf seed) (order.val.take n.val) ++ order.val.drop n.val ⦄ := by
  unfold link.hello.sort_by_key
  apply WP.spec_bind (sort_keys_spec order n seed _ 0#usize (by scalar_tac) hn
    (fun m hm => absurd hm (by simp)))
  intro keys hk
  apply outer_eq_spec seed n hn order.val order keys 1#usize (by simp) hk
  by_cases h0 : n.val = 0
  · rw [h0]; simp [insSort]
  · rw [show min (1#usize).val n.val = 1 by simp; omega]
    have hl : order.val.length = 10 := order.property
    obtain ⟨a, t, ht⟩ : ∃ a t, order.val = a :: t := by
      cases h : order.val with
      | nil => rw [h] at hl; simp at hl
      | cons a t => exact ⟨a, t, rfl⟩
    rw [ht]; simp [insSort, bubble_nil]

/-- The order `extension_order` gives: the base extensions, and the cookie when there is one,
sorted by `keyOf seed`. -/
def linkOrder (seed : Std.U16) (cookie : Bool) : List Std.U16 :=
  insSort (keyOf seed)
    (link.hello.EXTENSIONS.val ++ if cookie then [messages.extension_type.COOKIE] else [])

/-- With a cookie, the order is the one without, with the cookie put in at some place. -/
theorem linkOrder_cookie (seed : Std.U16) :
    ∃ k ≤ (linkOrder seed false).length, linkOrder seed true =
      (linkOrder seed false).take k ++ messages.extension_type.COOKIE ::
        (linkOrder seed false).drop k := by
  have e : linkOrder seed true = bubble (keyOf seed) (linkOrder seed false)
      messages.extension_type.COOKIE := by
    simp only [linkOrder, ite_true, ite_false, List.append_nil, insSort_snoc,
      Bool.false_eq_true]
  rw [e]; exact bubble_ins _ _ _

theorem extension_order_eq (seed : Std.U16) (cookie : Bool) :
    link.hello.extension_order seed cookie ⦃ r =>
      r.1.val.take r.2.val = linkOrder seed cookie ⦄ := by
  have hel : link.hello.EXTENSIONS.val.length = 9 := link.hello.EXTENSIONS.property
  have hlen9 : (Slice.len (Array.to_slice link.hello.EXTENSIONS)).val = 9 := by
    simp [Array.to_slice, Slice.len_val, Slice.length, hel]
  unfold link.hello.extension_order
  simp only [lift, bind_ok, Array.to_slice_mut]
  apply WP.spec_bind (PrfP.copy_prefix_spec core.marker.CopyU16 _ _)
  rintro ⟨c, s2⟩ ⟨hc, hs2⟩
  have hs2' : s2.val = link.hello.EXTENSIONS.val ++ [0#u16] := by
    simp only [Array.val_to_slice, Slice.from_val, Array.repeat_val, Slice.length,
      List.length_replicate, hel] at hc hs2
    rw [hs2, hc]
    simp [hel]
  have hl2 : s2.val.length = 10 := by rw [hs2', List.length_append, hel]; rfl
  have hv2 : (Array.from_slice (Array.repeat 10#usize 0#u16) s2).val = s2.val :=
    Array.from_slice_val _ _ hl2
  cases cookie
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (sort_by_key_eq _ _ seed (by omega))
    intro o ho
    simp only [WP.spec_ok]
    rw [hlen9] at ho ⊢
    rw [ho, hv2, hs2', List.take_append_of_le_length (by rw [insSort_length]; (try simp); (try omega))]
    try rw [List.take_of_length_le (by rw [insSort_length]; (try simp); (try omega))]
    try simp [linkOrder, List.take_append_of_le_length, hel]
  · simp only [↓reduceIte, bind_ok, core.slice.Slice.get_mut,
      core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get_mut, uncurry_apply_pair]
    have h9 : (Array.to_slice (Array.from_slice (Array.repeat 10#usize 0#u16) s2))[
        Slice.len (Array.to_slice link.hello.EXTENSIONS)]? = some 0#u16 := by
      rw [Slice.getElem?_Usize_eq, hlen9]
      simp [Array.to_slice, hv2, hs2', hel]
    rw [h9]
    simp only
    unfold link.hello.MAX_LINK_EXTENSIONS
    simp only [lift, bind_ok]
    step as ⟨n1, hn1⟩
    have hn1' : n1.val = 10 := by
      have : (Slice.len (Array.to_slice link.hello.EXTENSIONS)).val = 9 := hlen9
      omega
    apply WP.spec_bind (sort_by_key_eq _ n1 seed (by omega))
    intro o ho
    simp only [WP.spec_ok]
    have hset : (Slice.set_opt (Array.to_slice (Array.from_slice (Array.repeat 10#usize 0#u16) s2))
        (Slice.len (Array.to_slice link.hello.EXTENSIONS))
        (some messages.extension_type.COOKIE)).val =
        link.hello.EXTENSIONS.val ++ [messages.extension_type.COOKIE] := by
      simp only [Slice.set_opt_val_eq, Array.to_slice, hv2, hs2', hlen9]
      simp [link.hello.EXTENSIONS, List.set_opt]
    have hsl : (Slice.set_opt (Array.to_slice (Array.from_slice (Array.repeat 10#usize 0#u16) s2))
        (Slice.len (Array.to_slice link.hello.EXTENSIONS))
        (some messages.extension_type.COOKIE)).val.length = 10 := by
      rw [hset, List.length_append, hel]; rfl
    rw [Array.from_slice_val _ _ hsl, hset, hn1'] at ho
    have hlen : (link.hello.EXTENSIONS.val ++ [messages.extension_type.COOKIE]).length = 10 := by
      simp [hel]
    rw [List.take_of_length_le (le_of_eq hlen), List.drop_of_length_le (le_of_eq hlen),
      List.append_nil] at ho
    rw [hn1', ho, List.take_of_length_le (by rw [insSort_length, hlen])]
    simp [linkOrder]

/-! ## The ClientHello -/

/-- The ClientHello `link::hello::write_hello` writes, with its extensions in the order `ord`. -/
def linkHelloE (h : link.hello.LinkHello) (ord : List Std.U16) : Except EncodeError ByteArray :=
  cat (.ok (Tls.Spec.u8 1)) (framed 3 (cat (.ok (Tls.Spec.u16 0x0303))
    (cat (.ok (bs h.random.val)) (cat (framed 1 (.ok (bs h.session_id.val)))
      (cat (framed 2 (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val))
            link.hello.SUITES_13.val)
          (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) link.hello.SUITES_12.val)
            (.ok (Tls.Spec.u16 0x00ff)))))
        (cat (framed 1 (.ok (Tls.Spec.u8 0)))
          (framed 2 (encAll (fun t : Std.U16 => linkExtE h t.val) ord))))))))

theorem range_to_get {T : Type} (s : Slice T) (n : Std.Usize) (hn : n.val ≤ s.length) :
    ∃ s', core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T) s
      { «end» := n } = ok (some s') ∧ s'.val = s.val.take n.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  rw [if_pos hn]
  refine ⟨_, rfl, ?_⟩
  simp [List.slice]

theorem entries_array {n : Std.Usize} (w : codec.Writer) (a : Array Std.U16 n) (hw : WWf w) :
    messages.write_entries U16.Insts.Tls_clientMessagesEntry w (Array.to_slice a) ⦃ x =>
      Emit w (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) a.val) x ∧ Back x.2.2 ⦄ := by
  have h := entries_spec u16_entry w (Array.to_slice a) hw
  rwa [show (Array.to_slice a).val = a.val from by simp [Array.to_slice]] at h

set_option maxHeartbeats 2000000 in
theorem link_write_hello_at (w : codec.Writer) (h : link.hello.LinkHello) (hw : WWf w)
    (o : Array Std.U16 10#usize) (n : Std.Usize) (hn : n.val ≤ 10)
    (heo : link.hello.extension_order h.order_seed (core.option.Option.is_some h.cookie) =
      ok (o, n)) :
    link.hello.write_hello w h ⦃ x => Emit w (linkHelloE h (o.val.take n.val)) x ∧ True ⦄ := by
  have hQ : OnOk (fun _ : Ret Unit => True) := fun _ _ _ => trivial
  have t1 : messages.handshake_type.CLIENT_HELLO.val = 1 := by
    simp [messages.handshake_type.CLIENT_HELLO]
  have t2 : messages.TLS12.val = 0x0303 := by simp [messages.TLS12]
  have t3 : link.hello.EMPTY_RENEGOTIATION_INFO_SCSV.val = 0x00ff := by
    simp [link.hello.EMPTY_RENEGOTIATION_INFO_SCSV]
  unfold link.hello.write_hello
  have z1 : bs (Array.make 1#usize [0#u8]).val = Tls.Spec.u8 0 := by
    show bs [0#u8] = _
    apply bs_eq_of_data; simp [w8, Tls.Spec.u8, Tls.Spec.uintBytes]
  have n3 : (3#usize).val = 3 := by simp
  have n2 : (2#usize).val = 2 := by simp
  refine tot_cat hw (St.refl hw) (Within.all _) (also (by rw [← t1]; exact u8_emit w _ hw))
    (by passes) hQ ?_
  rintro _ w1 _ e1 h1 s1 i1 -
  rw [ByteArray.empty_append] at s1 i1
  question
  refine tot_frame hw s1 (by simp) (by simp) (by rw [n3]; exact i1) (by passes) hQ ?_
  intro a w2 _ ha s2 i2
  question
  refine tot_cat hw s2 i2 (also (by rw [← t2]; exact u16_emit w2 _ s2.wf)) (by passes) hQ ?_
  rintro _ w3 _ e3 h3 s3 i3 -
  question
  simp only [lift, bind_ok]
  refine tot_cat hw s3 i3 (also (bytes_array_emit w3 h.random s3.wf)) (by passes) hQ ?_
  rintro _ w4 _ e4 h4 s4 i4 -
  question
  refine tot_cat hw s4 i4 (also (vector_array_emit w4 h.session_id s4.wf)) (by passes) hQ ?_
  rintro _ w5 _ e5 h5 s5 i5 -
  question
  refine tot_start hw s5 (n := 2#usize) (by simp) (by simp) (by rw [n2]; exact within_room i5)
    (by passes) hQ ?_
  intro a5 w6 _ ha5 s6
  question
  have i6 := within_open i5
  rw [← n2] at i6
  refine tot_cat hw s6 i6 (entries_array w6 link.hello.SUITES_13 s6.wf)
    (by passes) hQ ?_
  rintro _ w7 _ e7 h7 s7 i7 -
  question
  refine tot_cat hw s7 i7 (entries_array w7 link.hello.SUITES_12 s7.wf)
    (by passes) hQ ?_
  rintro _ w8 _ e8 h8 s8 i8 -
  question
  refine tot_step hw s8 (also (by
      have := u16_emit w8 link.hello.EMPTY_RENEGOTIATION_INFO_SCSV s8.wf; rwa [t3] at this)) i8
    (by passes) hQ ?_
  rintro _ w9 _ e9 h9 s9 -
  question
  have hS : cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) link.hello.SUITES_13.val)
      (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) link.hello.SUITES_12.val)
        (.ok (Tls.Spec.u16 0x00ff))) = .ok (e7 ++ e8 ++ e9) := by
    rw [h7, h8, ← ok_inj h9]; simp [cat, ByteArray.append_assoc]
  obtain ⟨hlt, i9⟩ := within_close i5 hS
  refine tot_end (q := e1 ++ Tls.Spec.uintBytes (3#usize).val 0 ++ e3 ++ e4 ++ e5)
    (b := e7 ++ e8 ++ e9) hw s9 (by rw [n2]; simp only [ByteArray.append_assoc])
    (by rw [ha5]) (by simp) (by simp)
    (by rw [n2]; exact hlt) (by passes) hQ ?_
  intro _ w10 _ l10 s10
  question
  rw [n2] at s10
  refine tot_cat hw s10 i9 (also (by rw [← z1]; exact vector_array_emit w10 (Array.make 1#usize [0#u8]) s10.wf))
    (by passes) hQ ?_
  rintro _ w11 _ e11 h11 s11 i11 -
  question
  refine tot_frame hw s11 (by simp) (by simp) (by rw [n2]; exact i11) (by passes) hQ ?_
  intro a' w12 _ ha' s12' i12
  question
  rw [heo]
  simp only [bind_ok, lift, uncurry_apply_pair]
  have hol : o.val.length = 10 := o.property
  obtain ⟨s6, hg6, hs6⟩ := range_to_get (Array.to_slice o) n
    (by simp only [Slice.length, Array.val_to_slice]; omega)
  rw [hg6, bind_ok]
  simp only [core.option.Option.unwrap_or_default, bind_ok]
  have hs6' : s6.val = o.val.take n.val := by rw [hs6, Array.val_to_slice]
  rw [show encAll (fun t : Std.U16 => linkExtE h t.val) (o.val.take n.val) =
    encAll (fun t : Std.U16 => linkExtE h t.val) s6.val by rw [hs6']] at i12
  refine tot_step hw s12' (write_extensions_spec h w12 s6 s12'.wf) i12 (by passes) hQ ?_
  rintro _ w13 _ e13 h13 s13 -
  rw [hs6'] at h13
  question
  have hH : linkHelloE h (o.val.take n.val) = cat (.ok e1) (framed 3 (cat (.ok (e3 ++ e4 ++ e5))
      (cat (framed 2 (.ok (e7 ++ e8 ++ e9))) (cat (.ok e11) (framed 2 (.ok e13)))))) := by
    unfold linkHelloE
    rw [hS, h5, h11, h13, ← ok_inj h1, ← ok_inj h3, ← ok_inj h4]
    cases framed 2 (.ok (e7 ++ e8 ++ e9)) <;> cases framed 2 (.ok e13) <;>
      simp [cat, ByteArray.append_assoc]
  have z2 : (Tls.Spec.uintBytes 2 0).size = 2 := uintBytes_size _ 0 (by simp) (by simp)
  have z3 : (Tls.Spec.uintBytes (3#usize).val 0).size = 3 := uintBytes_size _ 0 (by simp) (by simp)
  refine tot_end (q := e1 ++ Tls.Spec.uintBytes (3#usize).val 0 ++ e3 ++ e4 ++ e5 ++
      Tls.Spec.uintBytes 2 (e7 ++ e8 ++ e9).size ++ (e7 ++ e8 ++ e9) ++ e11) (b := e13)
    hw s13 (by rw [n2]) (by rw [ha']) (by simp) (by simp) ?_ (by passes) hQ ?_
  · intro e he
    rw [hH] at he
    obtain ⟨_, _, _, hb, _⟩ := cat_ok he
    obtain ⟨_, hb, _⟩ := framed_ok (by omega) (by omega) hb
    obtain ⟨_, _, _, hb, _⟩ := cat_ok hb
    obtain ⟨_, _, _, hb, _⟩ := cat_ok hb
    obtain ⟨_, _, _, hb, _⟩ := cat_ok hb
    obtain ⟨_, hb, hl, _⟩ := framed_ok (by omega) (by omega) hb
    rw [← ok_inj hb] at hl; rw [n2]; exact hl
  intro _ w14 _ l14 s14
  question
  rw [n2] at l14 s14
  refine tot_end (q := e1) (b := e3 ++ e4 ++ e5 ++ Tls.Spec.uintBytes 2 (e7 ++ e8 ++ e9).size ++
      (e7 ++ e8 ++ e9) ++ e11 ++ (Tls.Spec.uintBytes 2 e13.size ++ e13))
    hw s14 (by simp only [ByteArray.append_assoc]) ha (by simp) (by simp) ?_ (by passes) hQ ?_
  · intro e he
    rw [hH, framed_eq (n := 2) l10, framed_eq (n := 2) l14] at he
    obtain ⟨_, _, _, hb, _⟩ := cat_ok he
    obtain ⟨_, hb, hl, _⟩ := framed_ok (by omega) (by omega) hb
    simp only [cat] at hb
    rw [← ok_inj hb] at hl; rw [n3]; simpa only [ByteArray.append_assoc] using hl
  intro _ w15 _ l15 s15
  question
  rw [n3] at l15 s15
  refine ⟨⟨_, ?_, s15⟩, trivial⟩
  rw [hH, framed_eq (n := 2) l10, framed_eq (n := 2) l14]
  simp only [cat]
  rw [framed_eq (n := 3) (by simpa only [ByteArray.append_assoc] using l15)]
  simp only [ByteArray.append_assoc]

/-- `write_hello`: the ClientHello `linkHelloE` gives at the order `extension_order` draws from the
hello's seed, which holds each extension of `linkBase` once. -/
theorem link_write_hello_spec (w : codec.Writer) (h : link.hello.LinkHello) (hw : WWf w) :
    link.hello.write_hello w h ⦃ x => ∃ o n,
      link.hello.extension_order h.order_seed (core.option.Option.is_some h.cookie) = ok (o, n) ∧
      ((o.val.take n.val).map (·.val)).Perm (linkBase h.cookie.isSome) ∧
      Emit w (linkHelloE h (o.val.take n.val)) x ⦄ := by
  obtain ⟨⟨o, n⟩, heo, hn, hp⟩ := ChecksP.ok_of_spec
    (extension_order_spec h.order_seed (core.option.Option.is_some h.cookie))
  have hb : core.option.Option.is_some h.cookie = h.cookie.isSome := by
    cases h.cookie <;> rfl
  have hn' : n.val ≤ 10 := by
    rw [hn]; cases core.option.Option.is_some h.cookie <;> simp [linkBase, linkTypes]
  apply WP.spec_mono (link_write_hello_at w h hw o n hn' heo)
  rintro x ⟨hx, -⟩
  exact ⟨o, n, heo, by rw [← hb]; exact hp, hx⟩

/-! ## The specification's ClientHello -/

/-- The extension of type `t` in the ClientHello `link::hello::write_hello` writes. The client
offers no pre-shared key, so section 4.2.9's `psk_key_exchange_modes` (45) never decides anything
(`checkServerHello` refuses a selected identity before it reads the modes) and stands as its
octets, as `status_request` (5) and `ec_point_formats` (11) do; the TLS 1.3 code's offer records no
modes either. -/
def linkValOf (h : link.hello.LinkHello) (t : Nat) : Tls.Spec.ExtensionValue :=
  if t = 0 then .serverNameList [⟨0, bs h.server_name.val⟩]
  else if t = 5 then .opaque 5 (bs [1#u8, 0#u8, 0#u8, 0#u8, 0#u8])
  else if t = 10 then .supportedGroups (link.hello.GROUPS.val.map (·.val))
  else if t = 11 then .opaque 11 (bs [1#u8, 0#u8])
  else if t = 13 then .signatureAlgorithms (link.hello.SCHEMES.val.map (·.val))
  else if t = 43 then .supportedVersionsClient [0x0304, 0x0303]
  else if t = 45 then .opaque 45 (bs [1#u8, 1#u8])
  else if t = 51 then .keyShareClient [⟨h.share_group.val, bs h.share.val⟩]
  else if t = 44 then .cookie (bs (match h.cookie with | none => [] | some c => c.val))
  else .opaque t ByteArray.empty

/-- Section 4.1.2's `ClientHello` that `link::hello::write_hello` writes at the order `ord`: the
TLS 1.3 and TLS 1.2 suites with the signaling suite, and the extensions of `ord` in turn. -/
def linkHelloOf (h : link.hello.LinkHello) (ord : List Std.U16) : Tls.Spec.ClientHello :=
  { random := bs h.random.val
    legacySessionId := bs h.session_id.val
    cipherSuites := link.hello.SUITES_13.val.map (·.val) ++ link.hello.SUITES_12.val.map (·.val) ++
      [0x00ff]
    legacyCompressionMethods := Tls.Spec.u8 0
    extensions := ord.map fun t => linkValOf h t.val }

/-- Section 4's floors on a link hello: a server name, a key share, and a cookie if any. -/
structure LinkFloors (h : link.hello.LinkHello) : Prop where
  sni : 1 ≤ h.server_name.val.length
  keyShare : 1 ≤ h.share.val.length
  cookieFloor : ∀ c, h.cookie = some c → 1 ≤ c.val.length

theorem link_ext_fwd {h : link.hello.LinkHello} {t : Nat} {b : ByteArray} (hf : LinkFloors h)
    (ht : t ∈ linkBase h.cookie.isSome) (he : linkExtE h t = .ok b) :
    Tls.Spec.encodeExtension (linkValOf h t) = .ok b := by
  have hb : t ∈ linkTypes ∨ (h.cookie.isSome ∧ t = 44) := by
    unfold linkBase at ht
    cases hc : h.cookie.isSome <;> simp_all
  simp only [linkTypes, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨hs, rfl⟩)
  · have e : linkExtE h 0 = serverNameE (bs h.server_name.val) := by
      simp [linkExtE, linkBodyE, serverNameE]
    rw [e] at he
    simpa [linkValOf] using name_fwd hf.sni he
  · have e : linkExtE h 5 = .ok (Tls.Spec.u16 5 ++ Tls.Spec.u16 5 ++
        bs [1#u8, 0#u8, 0#u8, 0#u8, 0#u8]) := by
      simp (config := { decide := true }) only [linkExtE, linkBodyE, ite_true, ite_false]; decide +kernel
    rw [e] at he
    rw [← ok_inj he]
    simp (config := { decide := true }) only [linkValOf, ite_true, ite_false]; decide +kernel
  · have e : linkExtE h 10 = codesE 10 (Array.to_slice link.hello.GROUPS) := by
      simp [linkExtE, linkBodyE, codesE, Array.to_slice]
    rw [e] at he
    have := codes_ext_fwd (v := .supportedGroups (link.hello.GROUPS.val.map (·.val)))
      (show (10 : Nat) < 2 ^ 16 by decide) (by simp [Array.to_slice]; rfl) (by decide) (by decide)
      (by simp [Array.to_slice, link.hello.GROUPS]) he
    simpa [linkValOf] using this
  · have e : linkExtE h 11 = .ok (Tls.Spec.u16 11 ++ Tls.Spec.u16 2 ++ bs [1#u8, 0#u8]) := by
      simp (config := { decide := true }) only [linkExtE, linkBodyE, ite_true, ite_false]; decide +kernel
    rw [e] at he
    rw [← ok_inj he]
    simp (config := { decide := true }) only [linkValOf, ite_true, ite_false]; decide +kernel
  · have e : linkExtE h 13 = codesE 13 (Array.to_slice link.hello.SCHEMES) := by
      simp [linkExtE, linkBodyE, codesE, Array.to_slice]
    rw [e] at he
    have := codes_ext_fwd (v := .signatureAlgorithms (link.hello.SCHEMES.val.map (·.val)))
      (show (13 : Nat) < 2 ^ 16 by decide) (by simp [Array.to_slice]; rfl) (by decide) (by decide)
      (by simp [Array.to_slice, link.hello.SCHEMES]) he
    simpa [linkValOf] using this
  · have e : linkExtE h 23 = .ok (Tls.Spec.u16 23 ++ Tls.Spec.u16 0 ++ ByteArray.empty) := by
      simp (config := { decide := true }) only [linkExtE, linkBodyE, ite_true, ite_false]; decide +kernel
    rw [e] at he
    rw [← ok_inj he]
    simp (config := { decide := true }) only [linkValOf, ite_true, ite_false]; decide +kernel
  · have e : linkExtE h 43 = .ok (Tls.Spec.u16 43 ++ Tls.Spec.u16 5 ++ (Tls.Spec.u8 4 ++
        (Tls.Spec.u16 0x0304 ++ Tls.Spec.u16 0x0303))) := by
      simp (config := { decide := true }) only [linkExtE, linkBodyE, ite_true, ite_false]; decide +kernel
    rw [e] at he
    rw [← ok_inj he]
    simp (config := { decide := true }) only [linkValOf, ite_true, ite_false]; decide +kernel
  · have e : linkExtE h 45 = .ok (Tls.Spec.u16 45 ++ Tls.Spec.u16 2 ++ bs [1#u8, 1#u8]) := by
      simp (config := { decide := true }) only [linkExtE, linkBodyE, ite_true, ite_false]; decide +kernel
    rw [e] at he
    rw [← ok_inj he]
    simp (config := { decide := true }) only [linkValOf, ite_true, ite_false]; decide +kernel
  · let k : messages.KeyShareEntry := ⟨h.share_group, h.share⟩
    have hk : encAll shareE [k] = cat (.ok (Tls.Spec.u16 h.share_group.val))
        (framed 2 (.ok (bs h.share.val))) := by
      simp only [encAll, shareE, k]
      cases framed 2 (.ok (bs h.share.val)) <;> simp [cat, ByteArray.append_empty]
    have e : linkExtE h 51 = extE 51 (framed 2 (encAll shareE [k])) := by
      rw [hk]; simp [linkExtE, linkBodyE]
    rw [e] at he
    have := list_ext_fwd (v := .keyShareClient [shareOf k]) (g := shareOf)
      (spec := Tls.Spec.encodeKeyShareEntry) (floor := 0)
      (show (51 : Nat) < 2 ^ 16 by decide) rfl
      (fun x hx b hb => by
        simp only [List.mem_singleton] at hx; subst hx; exact share_fwd hf.keyShare hb)
      (fun _ _ => Nat.zero_le _) he
    simpa [linkValOf, shareOf, k] using this
  · obtain ⟨c, hc⟩ : ∃ c, h.cookie = some c := Option.isSome_iff_exists.mp hs
    have e : linkExtE h 44 = extE 44 (framed 2 (.ok (bs c.val))) := by
      simp [linkExtE, linkBodyE, hc]
    rw [e] at he
    obtain ⟨d, h2⟩ := extE_ok he
    rw [h2] at he
    have := extension_fwd (v := .cookie (bs c.val)) (show (44 : Nat) < 2 ^ 16 by decide)
      (vector_fwd h2 (by decide) (by omega) (by omega) (by simpa using hf.cookieFloor c hc) (by omega))
      he
    simpa [linkValOf, hc] using this

theorem encAll_mem_size {T : Type} {enc : T → Except EncodeError ByteArray} :
    ∀ {l : List T} {x : T} {b c : ByteArray}, encAll enc l = .ok b → x ∈ l → enc x = .ok c →
      c.size ≤ b.size
  | [], _, _, _, _, hx, _ => absurd hx (List.not_mem_nil)
  | y :: ys, x, b, c, h, hx, hc => by
    obtain ⟨a, d, ha, hd, rfl⟩ := encAll_cons_inv h
    rw [ByteArray.size_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hc] at ha; rw [ok_inj ha]; omega
    · have := encAll_mem_size hd hx hc; omega

theorem link_suites_join {c : ByteArray}
    (h : framed 2 (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val))
        link.hello.SUITES_13.val)
      (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) link.hello.SUITES_12.val)
        (.ok (Tls.Spec.u16 0x00ff)))) = .ok c) :
    framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val))
      (link.hello.SUITES_13.val ++ link.hello.SUITES_12.val ++ [0x00ff#u16])) = .ok c := by
  obtain ⟨b, hb, _, _, _⟩ := framed_ok (by omega) (by omega) h
  obtain ⟨x, y, hx, hy, rfl, _⟩ := cat_ok hb
  obtain ⟨y1, y2, hy1, hy2, rfl, _⟩ := cat_ok hy
  have h3 : encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) [0x00ff#u16] = .ok y2 := by
    rw [← ok_inj hy2]; simp [encAll]
  rw [encAll_append_fwd (encAll_append_fwd hx hy1) h3, ByteArray.append_assoc, ← hb]
  exact h

/-- A ClientHello that `link::hello::write_hello` can write at an order of `linkBase`, the
specification encodes. -/
theorem link_hello_fwd {h : link.hello.LinkHello} {ord : List Std.U16} {e : ByteArray}
    (hf : LinkFloors h) (hord : (ord.map (·.val)).Perm (linkBase h.cookie.isSome))
    (he : linkHelloE h ord = .ok e) :
    Tls.Spec.encodeClientHello (linkHelloOf h ord) = .ok e := by
  unfold linkHelloE at he
  obtain ⟨t, x, ht, h0, rfl, _⟩ := cat_ok he
  obtain ⟨body, hb, hlt, rfl, _⟩ := framed_ok (by omega) (by omega) h0
  obtain ⟨v, y, hv, h1, q1, _⟩ := cat_ok hb
  obtain ⟨r, y, hr, h1, q2, _⟩ := cat_ok h1
  obtain ⟨s, y, hs, h1, q3, _⟩ := cat_ok h1
  obtain ⟨c, y, hc, h1, q4, _⟩ := cat_ok h1
  obtain ⟨m, z, hm, hx, q5, _⟩ := cat_ok h1
  obtain ⟨b, hbk, _, _, _⟩ := framed_ok (by omega) (by omega) hx
  have hmem : ∀ x ∈ ord, x.val ∈ linkBase h.cookie.isSome := fun x hx =>
    hord.subset (List.mem_map_of_mem hx)
  rw [hbk] at hx
  have hc := link_suites_join hc
  have h8 : 8 ≤ b.size := by
    obtain ⟨v43, hv43, h43⟩ : ∃ v ∈ ord, v.val = 43 := by
      have : 43 ∈ ord.map (·.val) := hord.symm.subset (by simp [linkBase, linkTypes])
      simpa using this
    have e43 : linkExtE h v43.val = .ok (Tls.Spec.u16 43 ++ Tls.Spec.u16 5 ++ (Tls.Spec.u8 4 ++
        (Tls.Spec.u16 0x0304 ++ Tls.Spec.u16 0x0303))) := by
      rw [h43]; simp (config := { decide := true }) only [linkExtE, linkBodyE, ite_true, ite_false]; decide +kernel
    have := encAll_mem_size (enc := fun t : Std.U16 => linkExtE h t.val) hbk hv43 e43
    simp only [ByteArray.size_append, u16_size, u8_size] at this
    omega
  obtain ⟨rs, hrs, hrb⟩ := encAll_fwd (g := fun t : Std.U16 => linkValOf h t.val)
    (spec := Tls.Spec.encodeExtension) ord (fun x hx b hb => link_ext_fwd hf (hmem x hx) hb) hbk
  have hsuites : (link.hello.SUITES_13.val ++ link.hello.SUITES_12.val ++ [0x00ff#u16]).map (·.val) =
      link.hello.SUITES_13.val.map (·.val) ++ link.hello.SUITES_12.val.map (·.val) ++ [0x00ff] := by
    simp
  have hbody : Tls.Spec.encodeClientHelloBody (linkHelloOf h ord) = .ok body := by
    unfold Tls.Spec.encodeClientHelloBody
    simp only [show (linkHelloOf h ord).random.size = 32 from by simp [linkHelloOf], ne_eq,
      not_true_eq_false, ite_false]
    have hcs := codes_fwd hc (by decide) (show 2 ^ 16 - 2 ≤ 2 ^ 16 - 2 by omega)
      (by simp [link.hello.SUITES_13, link.hello.SUITES_12])
    rw [hsuites] at hcs
    refine bind_ok_fwd (uint_fwd (by omega)) (bind_ok_fwd (vector_fwd hs (by decide) (by omega)
      (by omega) (by omega) (by simp [linkHelloOf])) (bind_ok_fwd hcs
      (bind_ok_fwd (vector_fwd hm (by decide) (by omega) (by omega)
        (show 1 ≤ (Tls.Spec.u8 0).size by rw [u8_size])
        (fun _ => show (Tls.Spec.u8 0).size ≤ 255 by rw [u8_size]; omega)) (bind_ok_fwd (a := z) ?_ ?_))))
    · unfold Tls.Spec.encodeExtensions
      refine bind_ok_fwd hrs ?_
      unfold Tls.Spec.Encoder.vectorOf
      rw [hrb]
      exact vector_fwd hx (by decide) (by omega) (by omega) h8 (by omega)
    · rw [q1, q2, q3, q4, q5, ← ok_inj hv, ← ok_inj hr]
      simp only [ByteArray.append_assoc]; rfl
  unfold Tls.Spec.encodeClientHello
  refine bind_ok_fwd hbody ?_
  unfold Tls.Spec.encodeHandshake
  refine bind_ok_fwd (uint_fwd (by decide)) (bind_ok_fwd (uint_fwd hlt) ?_)
  rw [← ok_inj ht, ← ByteArray.append_assoc]; rfl

theorem opaque_inv {t : Nat} {d0 b : ByteArray}
    (he : Tls.Spec.encodeExtension (.opaque t d0) = .ok b) : extE t (.ok d0) = .ok b := by
  obtain ⟨d, hd, h'⟩ := extension_inv he
  simp only [Tls.Spec.encodeExtensionData] at hd
  rw [← pure_inv hd] at h'
  exact h'

/-- What the specification encodes of a link hello's extension, `linkExtE` writes. -/
theorem link_ext_inv {h : link.hello.LinkHello} {t : Nat} {b : ByteArray}
    (he : Tls.Spec.encodeExtension (linkValOf h t) = .ok b) : linkExtE h t = .ok b := by
  unfold linkValOf at he
  unfold linkExtE linkBodyE
  split_ifs at he ⊢ with h0 h5 h10 h11 h13 h43 h45 h51 h44
  · subst h0
    have := name_inv he
    unfold serverNameE at this
    exact this
  · subst h5; exact opaque_inv he
  · subst h10
    obtain ⟨d, hd, h'⟩ := extension_inv he
    simp only [Tls.Spec.encodeExtensionData] at hd
    rw [codes_inv hd (by decide) (by decide)]
    exact h'
  · subst h11; exact opaque_inv he
  · subst h13
    obtain ⟨d, hd, h'⟩ := extension_inv he
    simp only [Tls.Spec.encodeExtensionData] at hd
    rw [codes_inv hd (by decide) (by decide)]
    exact h'
  · subst h43
    have k : Tls.Spec.encodeExtension (.supportedVersionsClient [0x0304, 0x0303]) =
        .ok (Tls.Spec.u16 43 ++ Tls.Spec.u16 5 ++ (Tls.Spec.u8 4 ++
          (Tls.Spec.u16 0x0304 ++ Tls.Spec.u16 0x0303))) := by decide +kernel
    rw [k] at he
    rw [← ok_inj he]
    decide +kernel
  · subst h45; exact opaque_inv he
  · subst h51
    let k : messages.KeyShareEntry := ⟨h.share_group, h.share⟩
    have hk : encAll shareE [k] = cat (.ok (Tls.Spec.u16 h.share_group.val))
        (framed 2 (.ok (bs h.share.val))) := by
      simp only [encAll, shareE, k]
      cases framed 2 (.ok (bs h.share.val)) <;> simp [cat, ByteArray.append_empty]
    obtain ⟨d, hd, h'⟩ := extension_inv he
    simp only [Tls.Spec.encodeExtensionData] at hd
    have := data_inv (enc := shareE) (spec := Tls.Spec.encodeKeyShareEntry) (g := shareOf)
      (fun _ _ h => shares_inv h) (l := [k]) hd (by decide) (by decide)
    rw [hk] at this
    rw [this]
    exact h'
  · subst h44
    obtain ⟨d, hd, h'⟩ := extension_inv he
    simp only [Tls.Spec.encodeExtensionData] at hd
    rw [vector_inv hd (n := 2) (by decide) (by decide)]
    exact h'
  · exact opaque_inv he

/-- What the specification encodes of a link hello, `linkHelloE` writes. -/
theorem link_hello_inv {h : link.hello.LinkHello} {ord : List Std.U16} {e : ByteArray}
    (he : Tls.Spec.encodeClientHello (linkHelloOf h ord) = .ok e) : linkHelloE h ord = .ok e := by
  unfold Tls.Spec.encodeClientHello at he
  obtain ⟨body, hb, he⟩ := bind_ok_inv he
  unfold Tls.Spec.encodeHandshake at he
  obtain ⟨t, ht, he⟩ := bind_ok_inv he
  obtain ⟨l, hl, he⟩ := bind_ok_inv he
  have he := pure_inv he
  have hlt : body.size < 256 ^ 3 := by
    by_contra hc
    unfold Tls.Spec.Encoder.uint at hl
    rw [ite_of_neg hc] at hl; cases hl
  have hB : cat (.ok (Tls.Spec.u16 0x0303))
      (cat (.ok (bs h.random.val)) (cat (framed 1 (.ok (bs h.session_id.val)))
      (cat (framed 2 (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val))
            link.hello.SUITES_13.val)
          (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) link.hello.SUITES_12.val)
            (.ok (Tls.Spec.u16 0x00ff)))))
        (cat (framed 1 (.ok (Tls.Spec.u8 0)))
          (framed 2 (encAll (fun t : Std.U16 => linkExtE h t.val) ord)))))) = .ok body := by
    unfold Tls.Spec.encodeClientHelloBody at hb
    simp only [show (linkHelloOf h ord).random.size = 32 from by simp [linkHelloOf], ne_eq,
      not_true_eq_false, ite_false] at hb
    obtain ⟨v, hv, hb⟩ := bind_ok_inv hb
    obtain ⟨s, hs, hb⟩ := bind_ok_inv hb
    obtain ⟨c, hc, hb⟩ := bind_ok_inv hb
    obtain ⟨m, hm, hb⟩ := bind_ok_inv hb
    obtain ⟨x, hx, hb⟩ := bind_ok_inv hb
    have hb := pure_inv hb
    unfold Tls.Spec.encodeExtensions at hx
    obtain ⟨r, hr, hx⟩ := bind_ok_inv hx
    have hr : encAll (fun t : Std.U16 => linkExtE h t.val) ord = .ok (Tls.Spec.concatAll r) :=
      encAll_mapM (g := fun t : Std.U16 => linkValOf h t.val) (fun _ _ h => link_ext_inv h) _ r hr
    have hsuites : (linkHelloOf h ord).cipherSuites =
        (link.hello.SUITES_13.val ++ link.hello.SUITES_12.val ++ [0x00ff#u16]).map (·.val) := by
      simp [linkHelloOf]
    rw [hsuites] at hc
    have hc := codes_inv hc (by decide) (by decide)
    have hsj : framed 2 (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val))
          link.hello.SUITES_13.val)
        (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) link.hello.SUITES_12.val)
          (.ok (Tls.Spec.u16 0x00ff)))) = .ok c := by
      obtain ⟨bb, hbb, _, _, _⟩ := framed_ok (by omega) (by omega) hc
      obtain ⟨a12, a3, h12, h3, rfl⟩ := encAll_append _ hbb
      obtain ⟨a1, a2, h1, h2, rfl⟩ := encAll_append _ h12
      have e3 : a3 = Tls.Spec.u16 0x00ff := by
        obtain ⟨a, b, ha, hb, rfl⟩ := encAll_cons_inv h3
        rw [← ok_inj ha, ← ok_inj hb, ByteArray.append_empty]; rfl
      rw [hbb, e3] at hc
      rw [h1, h2]
      simp only [cat]
      rw [← ByteArray.append_assoc]; exact hc
    rw [hr, show framed 2 (.ok (Tls.Spec.concatAll r)) = .ok x from
        vector_inv hx (n := 2) (by decide) (by decide),
      show framed 1 (.ok (bs h.session_id.val)) = .ok s from
        vector_inv hs (n := 1) (by decide) (by decide),
      show framed 1 (.ok (Tls.Spec.u8 0)) = .ok m from
        vector_inv hm (n := 1) (by decide) (by decide), hsj]
    simp only [cat]
    rw [← hb, ← uint_inv hv]
    simp only [ByteArray.append_assoc]
    rfl
  unfold linkHelloE
  rw [hB, framed_eq hlt]
  simp only [cat]
  rw [← he, ← uint_inv ht, ← uint_inv hl, ByteArray.append_assoc]
  rfl

/-! ## The ClientHello fits its buffer -/

/-- The size of the extension of type `t` that `LinkHello::extension` writes. -/
def linkExtSize (h : link.hello.LinkHello) (t : Nat) : Nat :=
  if t = 0 then 9 + h.server_name.val.length
  else if t = 5 then 9
  else if t = 10 then 12
  else if t = 11 then 6
  else if t = 13 then 24
  else if t = 43 then 9
  else if t = 45 then 6
  else if t = 51 then 10 + h.share.val.length
  else if t = 44 then 6 + (match h.cookie with | none => [] | some c => c.val).length
  else 4

theorem ext_size {t : Nat} {X : Except EncodeError ByteArray} {c : ByteArray}
    (h : extE t X = .ok c) : ∃ d, X = .ok d ∧ c.size = 4 + d.size := by
  obtain ⟨a, d, ha, hd, _, hs⟩ := cat_ok h
  obtain ⟨d', hd', _, _, hs'⟩ := framed_ok (by omega) (by omega) hd
  rw [← ok_inj ha, u16_size] at hs
  exact ⟨d', hd', by omega⟩

theorem framed2_size {X : Except EncodeError ByteArray} {c : ByteArray} (h : framed 2 X = .ok c) :
    ∃ d, X = .ok d ∧ c.size = 2 + d.size := by
  obtain ⟨d, hd, _, _, hs⟩ := framed_ok (by omega) (by omega) h
  exact ⟨d, hd, hs⟩

theorem link_ext_size {h : link.hello.LinkHello} {t : Nat} {c : ByteArray}
    (he : linkExtE h t = .ok c) : c.size = linkExtSize h t := by
  obtain ⟨d, hd, hs⟩ := ext_size he
  rw [hs]
  unfold linkBodyE at hd
  unfold linkExtSize
  split_ifs at hd ⊢
  · obtain ⟨d1, h1, s1⟩ := framed2_size hd
    obtain ⟨a, b, ha, hb, _, s2⟩ := cat_ok h1
    obtain ⟨b', hb', s3⟩ := framed2_size hb
    rw [← ok_inj ha, u8_size] at s2
    rw [← ok_inj hb', bs_size] at s3
    omega
  · rw [← ok_inj hd, bs_size]; rfl
  · obtain ⟨d1, h1, s1⟩ := framed2_size hd
    have := u16s_size _ h1
    rw [s1, this]; simp [link.hello.GROUPS]
  · rw [← ok_inj hd, bs_size]; rfl
  · obtain ⟨d1, h1, s1⟩ := framed2_size hd
    have := u16s_size _ h1
    rw [s1, this]; simp [link.hello.SCHEMES]
  · obtain ⟨a, b, ha, hb, _, s2⟩ := cat_ok hd
    obtain ⟨a', b', ha', hb', _, s3⟩ := cat_ok hb
    rw [← ok_inj ha, u8_size] at s2
    rw [← ok_inj ha', u16_size] at s3
    rw [← ok_inj hb', u16_size] at s3
    omega
  · rw [← ok_inj hd, bs_size]; rfl
  · obtain ⟨d1, h1, s1⟩ := framed2_size hd
    obtain ⟨a, b, ha, hb, _, s2⟩ := cat_ok h1
    obtain ⟨b', hb', s3⟩ := framed2_size hb
    rw [← ok_inj ha, u16_size] at s2
    rw [← ok_inj hb', bs_size] at s3
    omega
  · obtain ⟨d1, h1, s1⟩ := framed2_size hd
    rw [← ok_inj h1, bs_size] at s1
    omega
  · rw [← ok_inj hd]; rfl

theorem encAll_size_sum {T : Type} {enc : T → Except EncodeError ByteArray} {sz : T → Nat}
    (hs : ∀ x c, enc x = .ok c → c.size = sz x) :
    ∀ {l : List T} {b : ByteArray}, encAll enc l = .ok b → b.size = (l.map sz).sum
  | [], b, h => by rw [← ok_inj h]; rfl
  | x :: xs, b, h => by
    obtain ⟨a, d, ha, hd, rfl⟩ := encAll_cons_inv h
    rw [ByteArray.size_append, hs x a ha, encAll_size_sum hs hd]
    simp

/-- The ClientHello `link::hello::write_hello` writes at an order of `linkBase`: 186 octets and the
name, the share and the cookie. -/
theorem link_hello_size {h : link.hello.LinkHello} {ord : List Std.U16} {e : ByteArray}
    (hord : (ord.map (·.val)).Perm (linkBase h.cookie.isSome)) (he : linkHelloE h ord = .ok e) :
    e.size = 186 + h.server_name.val.length + h.share.val.length +
      (match h.cookie with | none => 0 | some c => 6 + c.val.length) ∧
    89 + h.server_name.val.length + h.share.val.length +
      (match h.cookie with | none => 0 | some c => 6 + c.val.length) < 256 ^ 2 := by
  unfold linkHelloE at he
  obtain ⟨x1, y1, a1, he, _, s1⟩ := cat_ok he
  obtain ⟨body, hb, _, _, s2⟩ := framed_ok (by omega) (by omega) he
  obtain ⟨x3, y3, a3, hb, _, s3⟩ := cat_ok hb
  obtain ⟨x4, y4, a4, hb, _, s4⟩ := cat_ok hb
  obtain ⟨x5, y5, a5, hb, _, s5⟩ := cat_ok hb
  obtain ⟨x6, y6, a6, hb, _, s6⟩ := cat_ok hb
  obtain ⟨x7, y7, a7, hb, _, s7⟩ := cat_ok hb
  rw [← ok_inj a1, u8_size] at s1
  rw [← ok_inj a3, u16_size] at s3
  have r4 : x4.size = 32 := by
    rw [← ok_inj a4, bs_size]; exact h.random.property
  obtain ⟨d5, h5, _, _, t5⟩ := framed_ok (by omega) (by omega) a5
  have r5 : d5.size = 32 := by
    rw [← ok_inj h5, bs_size]; exact h.session_id.property
  obtain ⟨d6, h6, t6⟩ := framed2_size a6
  obtain ⟨p, q, hp, hq, _, u1⟩ := cat_ok h6
  obtain ⟨p', q', hp', hq', _, u2⟩ := cat_ok hq
  have v1 := u16s_size _ hp
  have v2 := u16s_size _ hp'
  rw [← ok_inj hq', u16_size] at u2
  have l13 : link.hello.SUITES_13.val.length = 3 := link.hello.SUITES_13.property
  have l12 : link.hello.SUITES_12.val.length = 6 := link.hello.SUITES_12.property
  obtain ⟨d7, h7, _, _, t7⟩ := framed_ok (by omega) (by omega) a7
  rw [← ok_inj h7, u8_size] at t7
  obtain ⟨blk, hblk, hlt8, _, t8⟩ := framed_ok (by omega) (by omega) hb
  have hsum := encAll_size_sum (enc := fun t : Std.U16 => linkExtE h t.val)
    (sz := fun t : Std.U16 => linkExtSize h t.val) (fun _ _ hc => link_ext_size hc) hblk
  have hperm : (ord.map (fun t : Std.U16 => linkExtSize h t.val)).sum =
      ((linkBase h.cookie.isSome).map (linkExtSize h)).sum := by
    rw [← (hord.map (linkExtSize h)).sum_eq, List.map_map]; rfl
  rw [hperm] at hsum
  have hb' : ((linkBase h.cookie.isSome).map (linkExtSize h)).sum =
      89 + h.server_name.val.length + h.share.val.length +
        (match h.cookie with | none => 0 | some c => 6 + c.val.length) := by
    cases hc : h.cookie <;> simp [linkBase, linkTypes, linkExtSize, hc] <;> omega
  rw [hb'] at hsum
  constructor
  · omega
  · omega

/-! ## The buffer comes back -/

set_option maxHeartbeats 2000000 in
theorem list16_back (w : codec.Writer) (s : Slice Std.U16) : BackR (link.hello.list16 w s) := by
  unfold link.hello.list16
  backs_long

macro_rules | `(tactic| back_known) => `(tactic| exact list16_back _ _)

set_option maxHeartbeats 4000000 in
theorem link_body_back (w : codec.Writer) (t : Std.U16) (h : link.hello.LinkHello) :
    BackR (link.hello.extension_body w t h) := by
  unfold link.hello.extension_body
  backs_long

macro_rules | `(tactic| back_known) => `(tactic| exact link_body_back _ _ _)

set_option maxHeartbeats 2000000 in
theorem link_ext_back (h : link.hello.LinkHello) (w : codec.Writer) (t : Std.U16) :
    BackR (link.hello.LinkHello.Insts.Tls_clientLinkHelloExtensions.extension h w t) := by
  unfold link.hello.LinkHello.Insts.Tls_clientLinkHelloExtensions.extension
  backs_long

/-- The loop over the order composes the extensions' hand-backs. -/
theorem ext_loop_back (h : link.hello.LinkHello) (order : Slice Std.U16) :
    ∀ (n : Nat) (back : codec.Writer → Slice Std.U8) (w : codec.Writer) (i : Std.Usize)
      (res : core.result.Result Unit codec.Overflow) (y),
      order.length - i.val ≤ n → (∀ v, back v = v.out) →
      link.hello.write_extensions_loop link.hello.LinkHello.Insts.Tls_clientLinkHelloExtensions
        back w h order i res = ok y → ∀ s, y.2.2.2 s = s := by
  intro n
  induction n with
  | zero =>
    intro back w i res y hn hb hl
    unfold link.hello.write_extensions_loop at hl
    rw [loop] at hl
    obtain ⟨r, hr, hl⟩ := bind_ok_run hl
    unfold link.hello.write_extensions_loop.body at hr
    obtain ⟨b, hb', hr⟩ := bind_ok_run hr
    split at hr
    · dsimp only at hr
      split at hr
      · rename_i hlt; exfalso; scalar_tac
      · simp only [ok.injEq] at hr; subst hr
        simp only [ok.injEq] at hl; subst hl
        intro s; exact hb _
    · simp only [ok.injEq] at hr; subst hr
      simp only [ok.injEq] at hl; subst hl
      intro s; exact hb _
  | succ n ih =>
    intro back w i res y hn hb hl
    unfold link.hello.write_extensions_loop at hl
    rw [loop] at hl
    obtain ⟨r, hr, hl⟩ := bind_ok_run hl
    unfold link.hello.write_extensions_loop.body at hr
    obtain ⟨b, hb', hr⟩ := bind_ok_run hr
    split at hr
    · dsimp only at hr
      split at hr
      · rename_i hlt
        obtain ⟨o, _, hr⟩ := bind_ok_run hr
        obtain ⟨o1, _, hr⟩ := bind_ok_run hr
        obtain ⟨t, _, hr⟩ := bind_ok_run hr
        obtain ⟨⟨r1, w1, b1⟩, hw1, hr⟩ := bind_ok_run hr
        have hb1 := link_ext_back h w t _ hw1
        obtain ⟨i2, hi2, hr⟩ := bind_ok_run hr
        simp only [ok.injEq] at hr; subst hr
        have hi2 : i2.val = i.val + 1 := by
          have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          rw [hi2, WP.spec_ok] at hs; simpa using hs
        exact ih (fun w2 => back { out := (b1 w2).out, len := w.len }) w1 i2 r1 y (by omega)
          (fun v => (hb _).trans (hb1 v)) hl
      · simp only [ok.injEq] at hr; subst hr
        simp only [ok.injEq] at hl; subst hl
        intro s; exact hb _
    · simp only [ok.injEq] at hr; subst hr
      simp only [ok.injEq] at hl; subst hl
      intro s; exact hb _

theorem write_extensions_back (w : codec.Writer) (h : link.hello.LinkHello) (order : Slice Std.U16) :
    BackR (link.hello.write_extensions link.hello.LinkHello.Insts.Tls_clientLinkHelloExtensions
      link.hello.LinkHello.Insts.CoreMarkerCopy w h order) := by
  intro x hx
  unfold link.hello.write_extensions at hx
  obtain ⟨y, hy, hx⟩ := bind_ok_run hx
  have := ext_loop_back h order _ _ w 0#usize (.Ok ()) y (le_refl _) (fun v => rfl) hy
  obtain ⟨s, i, res, b⟩ := y
  simp only [uncurry_apply_pair, ok.injEq] at hx
  subst hx
  intro v; exact this _

macro_rules | `(tactic| back_known) => `(tactic| exact write_extensions_back _ _ _)

set_option maxHeartbeats 4000000 in
theorem link_write_hello_back (w : codec.Writer) (h : link.hello.LinkHello) :
    BackR (link.hello.write_hello w h) := by
  unfold link.hello.write_hello
  repeat' first
    | (with_reducible refine back_ok ?_
       intro v
       repeat first | rfl | refine ((by assumption : Back _) _).trans ?_)
    | (with_reducible_and_instances refine back_call (by back_known) ?_; intro _ _ _ _)
    | split
    | (with_reducible_and_instances refine back_bind ?_; intro ⟨_, _⟩)
    | (with_reducible_and_instances refine back_bind ?_; intro _)
    | simp only [uncurry_apply_pair]

/-! ## `encode_link_hello` -/

/-- `encode_link_hello`: what it returns, the specification encodes, at the order
`extension_order` draws, which holds each extension of `linkBase` once; it refuses only a name or
share over its caps, or a hello the specification cannot encode. -/
theorem link_encode_spec (h : link.hello.LinkHello) (hf : LinkFloors h) :
    link.hello.encode_link_hello h ⦃ r => match r with
      | .Ok ch => ∃ o n,
          link.hello.extension_order h.order_seed (core.option.Option.is_some h.cookie) =
            ok (o, n) ∧
          ((o.val.take n.val).map (·.val)).Perm (linkBase h.cookie.isSome) ∧
          Tls.Spec.encodeClientHello (linkHelloOf h (o.val.take n.val)) = .ok (bs ch.val)
      | .Err _ => cache.MAX_NAME_LEN.val < h.server_name.val.length ∨
          link.hello.MAX_SHARE.val < h.share.val.length ∨
          ∀ o n, link.hello.extension_order h.order_seed (core.option.Option.is_some h.cookie) =
            ok (o, n) → ∀ c, Tls.Spec.encodeClientHello (linkHelloOf h (o.val.take n.val)) ≠ .ok c ⦄ := by
  have z0 : (0#usize).val = 0 := by simp
  have mn : cache.MAX_NAME_LEN.val = 253 := by simp [cache.MAX_NAME_LEN]
  have ms : link.hello.MAX_SHARE.val = 97 := by simp [link.hello.MAX_SHARE]
  have mc : link.hello.MAX_COOKIE.val = 65535 := by simp [link.hello.MAX_COOKIE]
  unfold link.hello.encode_link_hello
  by_cases hgt : Slice.len h.server_name > cache.MAX_NAME_LEN
  · simp only [hgt, ↓reduceIte, WP.spec_ok]
    left
    have : (Slice.len h.server_name).val > cache.MAX_NAME_LEN.val := hgt
    simpa [Slice.len_val] using this
  simp only [hgt, ↓reduceIte]
  have hle : h.server_name.val.length ≤ 253 := by
    have : ¬ (Slice.len h.server_name).val > cache.MAX_NAME_LEN.val := hgt
    simp only [Slice.len_val, Slice.length] at this; omega
  by_cases hgt2 : Slice.len h.share > link.hello.MAX_SHARE
  · simp only [hgt2, ↓reduceIte, WP.spec_ok]
    right; left
    have : (Slice.len h.share).val > link.hello.MAX_SHARE.val := hgt2
    simpa [Slice.len_val] using this
  simp only [hgt2, ↓reduceIte]
  have hle2 : h.share.val.length ≤ 97 := by
    have : ¬ (Slice.len h.share).val > link.hello.MAX_SHARE.val := hgt2
    simp only [Slice.len_val, Slice.length] at this; omega
  -- One proof for both buffers: the capacity covers the hello.
  have main : ∀ (t : Std.Usize),
      (186 + 253 + 97 + (match h.cookie with | none => 0 | some _ => 6 + 65535) ≤ t.val) →
      (do
        let buf ← alloc.vec.from_elem core.clone.CloneU8 0#u8 t
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut buf)
        let (w, new_back) ← codec.Writer.new s
        let (r, w1, write_hello_back) ← link.hello.write_hello w h
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let n ← codec.Writer.impl.len w1
          let s1 := new_back { w with out := (write_hello_back w1).out }
          let buf1 := deref_mut_back s1
          let buf2 ← alloc.vec.Vec.truncate alloc.alloc.Global buf1 n
          ok (core.result.Result.Ok buf2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame codec.Overflow)
            residual) ⦃ r => match r with
        | .Ok ch => ∃ o n,
            link.hello.extension_order h.order_seed (core.option.Option.is_some h.cookie) =
              ok (o, n) ∧
            ((o.val.take n.val).map (·.val)).Perm (linkBase h.cookie.isSome) ∧
            Tls.Spec.encodeClientHello (linkHelloOf h (o.val.take n.val)) = .ok (bs ch.val)
        | .Err _ => cache.MAX_NAME_LEN.val < h.server_name.val.length ∨
            link.hello.MAX_SHARE.val < h.share.val.length ∨
            ∀ o n, link.hello.extension_order h.order_seed (core.option.Option.is_some h.cookie) =
              ok (o, n) → ∀ c, Tls.Spec.encodeClientHello (linkHelloOf h (o.val.take n.val)) ≠
                .ok c ⦄ := by
    intro t ht
    step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 t as ⟨buf, hbuf⟩
    simp only [alloc.vec.Vec.deref_mut, codec.Writer.new, bind_ok, uncurry_apply_pair, lift]
    have hWW : WWf { out := buf.slice, len := 0#usize } := by unfold WWf; simp
    obtain ⟨x, hx, o, n, heo, hp, hE⟩ := ChecksP.ok_of_spec (link_write_hello_spec _ h hWW)
    have hback := link_write_hello_back _ h x hx
    rw [hx]
    obtain ⟨r, w1, b⟩ := x
    simp only [bind_ok, uncurry_apply_pair]
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      right; right
      intro o' n' heo' c hc
      rw [show h.cookie.isSome = core.option.Option.is_some h.cookie from rfl, heo] at heo'
      simp only [ok.injEq, Prod.mk.injEq] at heo'
      obtain ⟨rfl, rfl⟩ := heo'
      have hi := link_hello_inv hc
      have h1 := hE _ hi
      obtain ⟨h2, h3⟩ := link_hello_size hp hi
      have hbl : buf.slice.val = List.replicate t.val 0#u8 := hbuf
      unfold room at h1
      simp only [Slice.length] at h1
      rw [hbl, List.length_replicate, z0] at h1
      cases hc' : h.cookie <;> simp only [hc'] at h2 h3 ht <;> omega
    | Ok a =>
      obtain ⟨e, he, hst⟩ := hE
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, codec.Writer.impl.len,
        alloc.vec.Vec.truncate, WP.spec_ok]
      have hch : bs (w1.out.val.take w1.len.val) = e := by
        have := hst.held
        simp only [wr, z0, List.take_zero, bs_nil, ByteArray.empty_append] at this
        exact this
      have hb : (b w1).out = w1.out := hback w1
      have hval : (alloc.vec.Vec.from (List.take w1.len.val (b w1).out.val) (by
          have := (b w1).out.property; simp only [List.length_take]; omega)).val =
          w1.out.val.take w1.len.val := by rw [alloc.vec.Vec.from_val, hb]
      refine ⟨o, n, heo, hp, ?_⟩
      rw [link_hello_fwd hf hp he, ← hch]
      exact congrArg (fun l => Except.ok (bs l)) hval.symm
  cases hc : h.cookie with
  | none =>
    simp only
    rw [← hc]
    unfold link.hello.MAX_LINK_HELLO
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨cap, hcap⟩
    exact main cap (by rw [hc]; simp only; (try simp only [mn, mc] at hi1 hi2 hcap); omega)
  | some c =>
    simp only
    rw [← hc]
    unfold link.hello.MAX_LINK_HELLO
    step as ⟨i2, hi2⟩
    step as ⟨cap, hcap⟩
    exact main cap (by rw [hc]; simp only; (try simp only [mn, mc] at hi2 hcap); omega)

/-- `encode_link_hello` writes section 4.1.2's ClientHello `linkHelloOf h` with its extensions in
the order `linkOrder`: the base ones, and the cookie if there is one, sorted by the seed's key. -/
theorem link_hello_spec (h : link.hello.LinkHello) (hf : LinkFloors h) :
    link.hello.encode_link_hello h ⦃ r => match r with
      | .Ok ch => Tls.Spec.encodeClientHello (linkHelloOf h (linkOrder h.order_seed h.cookie.isSome)) =
          .ok (bs ch.val)
      | .Err _ => cache.MAX_NAME_LEN.val < h.server_name.val.length ∨
          link.hello.MAX_SHARE.val < h.share.val.length ∨
          ∀ c, Tls.Spec.encodeClientHello (linkHelloOf h (linkOrder h.order_seed h.cookie.isSome)) ≠
            .ok c ⦄ := by
  obtain ⟨r, hr, heq⟩ := ChecksP.ok_of_spec
    (extension_order_eq h.order_seed (core.option.Option.is_some h.cookie))
  have hsome : core.option.Option.is_some h.cookie = h.cookie.isSome := rfl
  rw [hsome] at heq
  apply WP.spec_mono (link_encode_spec h hf)
  rintro (ch | e) hx
  · obtain ⟨o, n, ho, -, henc⟩ := hx
    rw [hr] at ho
    simp only [Result.ok.injEq] at ho
    subst ho
    rw [← heq]; exact henc
  · rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · refine Or.inr (Or.inr ?_)
      rw [← heq]; exact hx r.1 r.2 hr

end TlsClient.EncodeP
