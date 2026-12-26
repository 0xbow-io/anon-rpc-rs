import TlsClient.Proofs.EncodeFwd
import TlsClient.Proofs.Back
import TlsClient.Proofs.Hello
import TlsClient.Proofs.Checks

/-!
# The ClientHello that offers TLS 1.3 and TLS 1.2

`versions::hello::write_hello` writes the TLS 1.3 ClientHello of `messages::encode_client_hello`
with the TLS 1.2 offer added: the TLS 1.2 suites and the `renegotiation_info` signaling suite after
the TLS 1.3 suites, TLS 1.2 after TLS 1.3 in `supported_versions`, and `ec_point_formats` and
`extended_master_secret` before the cookie. `dualHelloE` is what it writes, and `dual_encode_spec`
shows that `versions::hello::encode` returns the specification's encoding of `dualHelloOf`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.EncodeP

open TlsClient.CodecP TlsClient.MessageP
open Tls.Spec (EncodeError)

/-- The extension block `versions::hello::extensions` writes. -/
def dualBlockE (f : messages.ClientHelloFields) : Except EncodeError ByteArray :=
  cat (nameE f.server_name) (cat (.ok (Tls.Spec.u16 43)) (cat (.ok (Tls.Spec.u16 5))
    (cat (.ok (Tls.Spec.u8 4)) (cat (.ok (Tls.Spec.u16 0x0304)) (cat (.ok (Tls.Spec.u16 0x0303))
      (cat (codesE 10 f.groups) (cat (sharesE f.key_shares) (cat (codesE 13 f.signature_schemes)
        (cat (alpnPartE f.alpn) (cat (.ok (Tls.Spec.u16 11)) (cat (.ok (Tls.Spec.u16 2))
          (cat (.ok (bs [1#u8, 0#u8])) (cat (.ok (Tls.Spec.u16 23)) (cat (.ok (Tls.Spec.u16 0))
            (cat (cookiePartE f.cookie) (.ok ByteArray.empty))))))))))))))))

/-- The ClientHello `versions::hello::write_hello` writes, with the TLS 1.2 suites `s12`. -/
def dualHelloE (f : messages.ClientHelloFields) (s12 : Slice Std.U16) :
    Except EncodeError ByteArray :=
  cat (.ok (Tls.Spec.u8 1)) (framed 3 (cat (.ok (Tls.Spec.u16 0x0303))
    (cat (.ok (bs f.random.val)) (cat (framed 1 (.ok (bs f.session_id.val)))
      (cat (framed 2 (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) f.cipher_suites.val)
          (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) s12.val)
            (.ok (Tls.Spec.u16 0x00ff)))))
        (cat (framed 1 (.ok (Tls.Spec.u8 0))) (framed 2 (dualBlockE f))))))))

theorem pair_emit (w : codec.Writer) (hw : WWf w) :
    codec.Writer.bytes w (Array.to_slice (Array.make 2#usize [1#u8, tls12.messages.UNCOMPRESSED]))
      ⦃ x => Emit w (.ok (bs [1#u8, 0#u8])) x ⦄ := by
  have h := bytes_emit w (Array.to_slice (Array.make 2#usize [1#u8, tls12.messages.UNCOMPRESSED]
    (by simp))) hw
  have hv : (Array.to_slice (Array.make 2#usize [1#u8, tls12.messages.UNCOMPRESSED]
      (by simp))).val = [1#u8, 0#u8] := by
    simp [Array.to_slice, tls12.messages.UNCOMPRESSED]
  rwa [hv] at h

theorem dual_extensions_spec (w : codec.Writer) (f : messages.ClientHelloFields) (hw : WWf w) :
    versions.hello.extensions w f ⦃ x => Emit w (dualBlockE f) x ∧ True ⦄ := by
  have hQ : OnOk (fun _ : Ret Unit => True) := fun _ _ _ => trivial
  have t1 : messages.extension_type.SUPPORTED_VERSIONS.val = 43 := by
    simp [messages.extension_type.SUPPORTED_VERSIONS]
  have t2 : messages.extension_type.SUPPORTED_GROUPS.val = 10 := by
    simp [messages.extension_type.SUPPORTED_GROUPS]
  have t3 : messages.extension_type.KEY_SHARE.val = 51 := by
    simp [messages.extension_type.KEY_SHARE]
  have t4 : messages.extension_type.SIGNATURE_ALGORITHMS.val = 13 := by
    simp [messages.extension_type.SIGNATURE_ALGORITHMS]
  have t5 : messages.extension_type.ALPN.val = 16 := by
    simp [messages.extension_type.ALPN]
  have t6 : messages.TLS13.val = 0x0304 := by simp [messages.TLS13]
  have t7 : messages.TLS12.val = 0x0303 := by simp [messages.TLS12]
  have t8 : tls12.messages.EC_POINT_FORMATS.val = 11 := by simp [tls12.messages.EC_POINT_FORMATS]
  have t9 : tls12.messages.EXTENDED_MASTER_SECRET.val = 23 := by
    simp [tls12.messages.EXTENDED_MASTER_SECRET]
  unfold versions.hello.extensions
  refine tot_cat hw (St.refl hw) (Within.all _) (server_name_spec w f.server_name hw) (by passes) hQ ?_
  rintro _ w1 _ e1 h1 s1 i1 -
  rw [ByteArray.empty_append] at s1 i1
  question
  refine tot_cat hw s1 i1 (also (by rw [← t1]; exact u16_emit w1 _ s1.wf)) (by passes) hQ ?_
  rintro _ w2 _ e2 h2 s2 i2 -
  question
  refine tot_cat hw s2 i2 (also (u16_emit w2 _ s2.wf)) (by passes) hQ ?_
  rintro _ w3 _ e3 h3 s3 i3 -
  question
  refine tot_cat hw s3 i3 (also (u8_emit w3 _ s3.wf)) (by passes) hQ ?_
  rintro _ w4 _ e4 h4 s4 i4 -
  question
  refine tot_cat hw s4 i4 (also (by rw [← t6]; exact u16_emit w4 _ s4.wf)) (by passes) hQ ?_
  rintro _ w5 _ e5 h5 s5 i5 -
  question
  refine tot_cat hw s5 i5 (also (by rw [← t7]; exact u16_emit w5 _ s5.wf)) (by passes) hQ ?_
  rintro _ w6 _ e6 h6 s6 i6 -
  question
  refine tot_cat hw s6 i6 (by unfold codesE; rw [← t2]; exact list_extension_spec u16_entry w6 _ f.groups s6.wf) (by passes) hQ ?_
  rintro _ w7 _ e7 h7 s7 i7 -
  question
  refine tot_cat hw s7 i7 (by unfold sharesE; rw [← t3]; exact list_extension_spec share_entry w7 _ f.key_shares s7.wf) (by passes) hQ ?_
  rintro _ w8 _ e8 h8 s8 i8 -
  question
  refine tot_cat hw s8 i8 (by unfold codesE; rw [← t4]; exact list_extension_spec u16_entry w8 _ f.signature_schemes s8.wf) (by passes) hQ ?_
  rintro _ w9 _ e9 h9 s9 i9 -
  question
  rw [is_empty_ok]
  simp only [bind_ok]
  by_cases he : f.alpn.val = []
  · rw [ite_of_pos (by simp [he])]
    have ha : alpnPartE f.alpn = .ok ByteArray.empty := by unfold alpnPartE; rw [ite_of_pos he]
    have i10 : Within (dualBlockE f) (e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9)
        (cat (.ok (Tls.Spec.u16 11)) (cat (.ok (Tls.Spec.u16 2))
          (cat (.ok (bs [1#u8, 0#u8])) (cat (.ok (Tls.Spec.u16 23)) (cat (.ok (Tls.Spec.u16 0))
            (cat (cookiePartE f.cookie) (.ok ByteArray.empty))))))) := by
      intro e h
      obtain ⟨b, hb, hle⟩ := i9 e h
      obtain ⟨x, c, hx, hc, _, hz⟩ := cat_ok hb
      exact ⟨c, hc, by omega⟩
    refine tot_cat hw s9 i10 (also (by rw [← t8]; exact u16_emit w9 _ s9.wf)) (by passes) hQ ?_
    rintro _ wa _ ea ga sa ia -
    question
    refine tot_cat hw sa ia (also (u16_emit wa _ sa.wf)) (by passes) hQ ?_
    rintro _ wb _ eb gb sb ib -
    question
    simp only [lift, bind_ok]
    refine tot_cat hw sb ib (also (pair_emit wb sb.wf)) (by passes) hQ ?_
    rintro _ wc _ ec gc sc ic -
    question
    refine tot_cat hw sc ic (also (by rw [← t9]; exact u16_emit wc _ sc.wf)) (by passes) hQ ?_
    rintro _ wd _ ed gd sd id -
    question
    refine tot_cat hw sd id (also (u16_emit wd _ sd.wf)) (by passes) hQ ?_
    rintro _ we _ ee ge se ie -
    question
    refine tot_cat hw se ie (cookie_spec we f.cookie se.wf) (by passes) hQ ?_
    rintro _ wf _ ef gf sf - -
    question
    refine ⟨⟨_, ?_, sf⟩, trivial⟩
    unfold dualBlockE
    have gf : cookiePartE f.cookie = _ := gf
    rw [h1, h7, h8, h9, ha, gf, ← ok_inj h2, ← ok_inj h3, ← ok_inj h4, ← ok_inj h5,
      ← ok_inj h6, ← ok_inj ga, ← ok_inj gb, ← ok_inj gc, ← ok_inj gd, ← ok_inj ge]
    simp only [cat, ByteArray.append_assoc, ByteArray.empty_append, ByteArray.append_empty]
  · rw [ite_of_neg (by simp [he])]
    refine tot_cat hw s9 i9 (P := fun x => ∀ a, x.1 = .Ok a → a.val = w9.len.val + 6)
      (by unfold alpnPartE; rw [ite_of_neg he, ← t5]
          exact list_extension_spec name_entry w9 _ f.alpn s9.wf) (by passes) hQ ?_
    rintro _ w10 _ e10 h10 s10 i10 -
    question
    refine tot_cat hw s10 i10 (also (by rw [← t8]; exact u16_emit w10 _ s10.wf)) (by passes) hQ ?_
    rintro _ wa _ ea ga sa ia -
    question
    refine tot_cat hw sa ia (also (u16_emit wa _ sa.wf)) (by passes) hQ ?_
    rintro _ wb _ eb gb sb ib -
    question
    simp only [lift, bind_ok]
    refine tot_cat hw sb ib (also (pair_emit wb sb.wf)) (by passes) hQ ?_
    rintro _ wc _ ec gc sc ic -
    question
    refine tot_cat hw sc ic (also (by rw [← t9]; exact u16_emit wc _ sc.wf)) (by passes) hQ ?_
    rintro _ wd _ ed gd sd id -
    question
    refine tot_cat hw sd id (also (u16_emit wd _ sd.wf)) (by passes) hQ ?_
    rintro _ we _ ee ge se ie -
    question
    refine tot_cat hw se ie (cookie_spec we f.cookie se.wf) (by passes) hQ ?_
    rintro _ wf _ ef gf sf - -
    question
    refine ⟨⟨_, ?_, sf⟩, trivial⟩
    unfold dualBlockE
    have gf : cookiePartE f.cookie = _ := gf
    rw [h1, h7, h8, h9, h10, gf, ← ok_inj h2, ← ok_inj h3, ← ok_inj h4, ← ok_inj h5,
      ← ok_inj h6, ← ok_inj ga, ← ok_inj gb, ← ok_inj gc, ← ok_inj gd, ← ok_inj ge]
    simp only [cat, ByteArray.append_assoc, ByteArray.append_empty]

theorem within_open {T R S : Except EncodeError ByteArray} {q : ByteArray}
    (h : Within T q (cat (framed 2 S) R)) : Within T (q ++ Tls.Spec.uintBytes 2 0) S := by
  intro e he
  obtain ⟨b, hb, hle⟩ := h e he
  obtain ⟨x, c, hx, _, _, hz⟩ := cat_ok hb
  obtain ⟨y, hy, _, _, hs⟩ := framed_ok (by omega) (by omega) hx
  exact ⟨y, hy, by rw [ByteArray.size_append, uintBytes_size _ _ (by omega) (by omega)]; omega⟩

theorem within_room {T R S : Except EncodeError ByteArray} {q : ByteArray}
    (h : Within T q (cat (framed 2 S) R)) : ∀ e, T = .ok e → q.size + 2 ≤ e.size := by
  intro e he
  obtain ⟨b, hb, hle⟩ := h e he
  obtain ⟨x, c, hx, _, _, hz⟩ := cat_ok hb
  obtain ⟨y, _, _, _, hs⟩ := framed_ok (by omega) (by omega) hx
  omega

theorem within_close {T R S : Except EncodeError ByteArray} {q b : ByteArray}
    (h : Within T q (cat (framed 2 S) R)) (hs : S = .ok b) :
    (∀ e, T = .ok e → b.size < 256 ^ 2) ∧ Within T (q ++ Tls.Spec.uintBytes 2 b.size ++ b) R := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨x, hx, _⟩ := h e he
    obtain ⟨y, c, hy, _, _, _⟩ := cat_ok hx
    obtain ⟨z, hz, hlt, _⟩ := framed_ok (by omega) (by omega) hy
    rw [hs] at hz; cases hz; exact hlt
  · obtain ⟨x, hx, hle⟩ := h e he
    obtain ⟨y, c, hy, hc, _, hxs⟩ := cat_ok hx
    obtain ⟨z, hz, _, _, hys⟩ := framed_ok (by omega) (by omega) hy
    rw [hs] at hz; cases hz
    refine ⟨c, hc, ?_⟩
    simp only [ByteArray.size_append, uintBytes_size _ _ (show 1 ≤ 2 by omega) (show 2 ≤ 4 by omega)]
    omega

theorem within_cat {T E R : Except EncodeError ByteArray} {q : ByteArray}
    (h : Within T q (cat E R)) : Within T q E := by
  intro e he
  obtain ⟨b, hb, hle⟩ := h e he
  obtain ⟨x, c, hx, _, _, hz⟩ := cat_ok hb
  exact ⟨x, hx, by omega⟩

set_option maxHeartbeats 2000000 in
theorem dual_write_hello_spec (w : codec.Writer) (f : messages.ClientHelloFields)
    (s12 : Slice Std.U16) (hw : WWf w) :
    versions.hello.write_hello w f s12 ⦃ x => Emit w (dualHelloE f s12) x ∧ True ⦄ := by
  have hQ : OnOk (fun _ : Ret Unit => True) := fun _ _ _ => trivial
  have t1 : messages.handshake_type.CLIENT_HELLO.val = 1 := by
    simp [messages.handshake_type.CLIENT_HELLO]
  have t2 : messages.TLS12.val = 0x0303 := by simp [messages.TLS12]
  have t3 : link.hello.EMPTY_RENEGOTIATION_INFO_SCSV.val = 0x00ff := by
    simp [link.hello.EMPTY_RENEGOTIATION_INFO_SCSV]
  unfold versions.hello.write_hello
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
  refine tot_cat hw s3 i3 (also (bytes_array_emit w3 f.random s3.wf)) (by passes) hQ ?_
  rintro _ w4 _ e4 h4 s4 i4 -
  question
  refine tot_cat hw s4 i4 (also (vector_array_emit w4 f.session_id s4.wf)) (by passes) hQ ?_
  rintro _ w5 _ e5 h5 s5 i5 -
  question
  refine tot_start hw s5 (n := 2#usize) (by simp) (by simp) (by rw [n2]; exact within_room i5)
    (by passes) hQ ?_
  intro a5 w6 _ ha5 s6
  question
  have i6 := within_open i5
  rw [← n2] at i6
  refine tot_cat hw s6 i6 (entries_spec u16_entry w6 f.cipher_suites s6.wf) (by passes) hQ ?_
  rintro _ w7 _ e7 h7 s7 i7 -
  question
  refine tot_cat hw s7 i7 (entries_spec u16_entry w7 s12 s7.wf) (by passes) hQ ?_
  rintro _ w8 _ e8 h8 s8 i8 -
  question
  refine tot_step hw s8 (also (by
      have := u16_emit w8 link.hello.EMPTY_RENEGOTIATION_INFO_SCSV s8.wf; rwa [t3] at this)) i8
    (by passes) hQ ?_
  rintro _ w9 _ e9 h9 s9 -
  question
  have hS : cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) f.cipher_suites.val)
      (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) s12.val)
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
  refine tot_step hw s12' (dual_extensions_spec w12 f s12'.wf) i12 (by passes) hQ ?_
  rintro _ w13 _ e13 h13 s13 -
  question
  have hH : dualHelloE f s12 = cat (.ok e1) (framed 3 (cat (.ok (e3 ++ e4 ++ e5))
      (cat (framed 2 (.ok (e7 ++ e8 ++ e9))) (cat (.ok e11) (framed 2 (.ok e13)))))) := by
    unfold dualHelloE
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

/-! ## The specification's ClientHello -/

/-- The extensions of the ClientHello `versions::hello::write_hello` writes. -/
def dualExtensionsOf (f : messages.ClientHelloFields) : List Tls.Spec.ExtensionValue :=
  (match f.server_name with
    | none => []
    | some s => [.serverNameList [⟨0, bs s.val⟩]]) ++
  [.supportedVersionsClient [0x0304, 0x0303], .supportedGroups (f.groups.val.map (·.val)),
    .keyShareClient (f.key_shares.val.map shareOf),
    .signatureAlgorithms (f.signature_schemes.val.map (·.val))] ++
  (if f.alpn.val = [] then [] else [.alpn (f.alpn.val.map fun s => bs s.val)]) ++
  [.opaque 11 (bs [1#u8, 0#u8]), .opaque 23 ByteArray.empty] ++
  (match f.cookie with
    | none => []
    | some c => [.cookie (bs c.val)])

/-- Section 4.2.2's `ClientHello` that `versions::hello::write_hello` writes: the TLS 1.3 hello of
`helloOf f` with the TLS 1.2 suites `s12`, the signaling suite, TLS 1.2 and two TLS 1.2
extensions added. -/
def dualHelloOf (f : messages.ClientHelloFields) (s12 : Slice Std.U16) : Tls.Spec.ClientHello :=
  { random := bs f.random.val
    legacySessionId := bs f.session_id.val
    cipherSuites := f.cipher_suites.val.map (·.val) ++ s12.val.map (·.val) ++ [0x00ff]
    legacyCompressionMethods := Tls.Spec.u8 0
    extensions := dualExtensionsOf f }

theorem dual_block_fwd {f : messages.ClientHelloFields} {b : ByteArray} (hf : Floors f)
    (h : dualBlockE f = .ok b) : encAll Tls.Spec.encodeExtension (dualExtensionsOf f) = .ok b := by
  unfold dualBlockE at h
  obtain ⟨e1, x, p1, h, q1, _⟩ := cat_ok h
  obtain ⟨c1, x, r1, h, q2, _⟩ := cat_ok h
  obtain ⟨c2, x, r2, h, q3, _⟩ := cat_ok h
  obtain ⟨c3, x, r3, h, q4, _⟩ := cat_ok h
  obtain ⟨c4, x, r4, h, q5, _⟩ := cat_ok h
  obtain ⟨c5, x, r5, h, q6, _⟩ := cat_ok h
  obtain ⟨e6, x, p6, h, q7, _⟩ := cat_ok h
  obtain ⟨e7, x, p7, h, q8, _⟩ := cat_ok h
  obtain ⟨e8, x, p8, h, q9, _⟩ := cat_ok h
  obtain ⟨e9, x, p9, h, q10, _⟩ := cat_ok h
  obtain ⟨c10, x, r10, h, q11, _⟩ := cat_ok h
  obtain ⟨c11, x, r11, h, q12, _⟩ := cat_ok h
  obtain ⟨c12, x, r12, h, q13, _⟩ := cat_ok h
  obtain ⟨c13, x, r13, h, q14, _⟩ := cat_ok h
  obtain ⟨c14, x, r14, h, q15, _⟩ := cat_ok h
  obtain ⟨e15, x, p15, h, q16, _⟩ := cat_ok h
  have h := ok_inj h
  have r1 := ok_inj r1
  have r2 := ok_inj r2
  have r3 := ok_inj r3
  have r4 := ok_inj r4
  have r5 := ok_inj r5
  have r10 := ok_inj r10
  have r11 := ok_inj r11
  have r12 := ok_inj r12
  have r13 := ok_inj r13
  have r14 := ok_inj r14
  subst h q16 q15 q14 q13 q12 q11 q10 q9 q8 q7 q6 q5 q4 q3 q2 q1 r1 r2 r3 r4 r5 r10 r11 r12 r13 r14
  have t1 : encAll Tls.Spec.encodeExtension (match f.server_name with
      | none => []
      | some s => [.serverNameList [⟨0, bs s.val⟩]]) = .ok e1 := by
    unfold nameE at p1
    cases hs : f.server_name with
    | none => rw [hs] at p1; exact p1
    | some s => rw [hs] at p1; exact encAll_single (name_fwd (hf.serverName s hs) p1)
  have tv : Tls.Spec.encodeExtension (.supportedVersionsClient [0x0304, 0x0303]) = .ok
      (Tls.Spec.u16 43 ++ Tls.Spec.u16 5 ++ Tls.Spec.u8 4 ++ Tls.Spec.u16 0x0304 ++
        Tls.Spec.u16 0x0303) := by
    decide +kernel
  have t6 : Tls.Spec.encodeExtension (.supportedGroups (f.groups.val.map (·.val))) = .ok e6 :=
    codes_ext_fwd (show (10 : Nat) < 2 ^ 16 by decide) rfl (by decide) (by decide) hf.groups p6
  have t8 : Tls.Spec.encodeExtension (.signatureAlgorithms (f.signature_schemes.val.map (·.val)))
      = .ok e8 := codes_ext_fwd (show (13 : Nat) < 2 ^ 16 by decide) rfl (by decide) (by decide) hf.schemes p8
  have t7 : Tls.Spec.encodeExtension (.keyShareClient (f.key_shares.val.map shareOf)) = .ok e7 :=
    list_ext_fwd (show (51 : Nat) < 2 ^ 16 by decide) rfl (fun x hx b hb => share_fwd (hf.shares x hx) hb)
      (fun _ _ => Nat.zero_le _) p7
  have t9 : encAll Tls.Spec.encodeExtension
      (if f.alpn.val = [] then [] else [.alpn (f.alpn.val.map fun s => bs s.val)]) = .ok e9 := by
    unfold alpnPartE at p9
    by_cases hn : f.alpn.val = []
    · rw [ite_of_pos hn] at p9 ⊢; exact p9
    · rw [ite_of_neg hn] at p9 ⊢
      refine encAll_single (list_ext_fwd (enc := fun s : Slice Std.U8 => framed 1 (.ok (bs s.val)))
        (show (16 : Nat) < 2 ^ 16 by decide) rfl (fun x hx b hb => vector_fwd hb (by decide) (by omega) (by omega)
          (by simpa using hf.alpn x hx) (by omega)) ?_ p9)
      intro b hb
      cases hl : f.alpn.val with
      | nil => exact absurd hl hn
      | cons x xs =>
        rw [hl] at hb
        obtain ⟨c, d, hc, _, rfl⟩ := encAll_cons_inv hb
        obtain ⟨y, hy, _, _, hz⟩ := framed_ok (by omega) (by omega) hc
        have h1 := hf.alpn x (by rw [hl]; simp)
        rw [← ok_inj hy] at hz
        have hz : c.size = 1 + x.val.length := by simpa using hz
        rw [ByteArray.size_append]; omega
  have t10 : encAll Tls.Spec.encodeExtension [.opaque 11 (bs [1#u8, 0#u8]),
      .opaque 23 ByteArray.empty] = .ok (Tls.Spec.u16 11 ++ Tls.Spec.u16 2 ++ bs [1#u8, 0#u8] ++
        (Tls.Spec.u16 23 ++ Tls.Spec.u16 0 ++ ByteArray.empty) ++ ByteArray.empty) := by
    decide +kernel
  have t15 : encAll Tls.Spec.encodeExtension (match f.cookie with
      | none => []
      | some c => [.cookie (bs c.val)]) = .ok e15 := by
    unfold cookiePartE at p15
    cases hs : f.cookie with
    | none => rw [hs] at p15; exact p15
    | some c =>
      rw [hs] at p15
      have p15 : extE 44 (framed 2 (.ok (bs c.val))) = .ok e15 := p15
      obtain ⟨d, h2⟩ := extE_ok p15
      rw [h2] at p15
      exact encAll_single (extension_fwd (show (44 : Nat) < 2 ^ 16 by decide) (vector_fwd h2 (by decide) (by omega) (by omega)
        (by simpa using hf.cookie c hs) (by omega)) p15)
  unfold dualExtensionsOf
  have m : encAll Tls.Spec.encodeExtension [.supportedVersionsClient [0x0304, 0x0303],
      .supportedGroups (f.groups.val.map (·.val)), .keyShareClient (f.key_shares.val.map shareOf),
      .signatureAlgorithms (f.signature_schemes.val.map (·.val))] = .ok
      ((Tls.Spec.u16 43 ++ Tls.Spec.u16 5 ++ Tls.Spec.u8 4 ++ Tls.Spec.u16 0x0304 ++
        Tls.Spec.u16 0x0303) ++ (e6 ++ (e7 ++ (e8 ++ ByteArray.empty)))) := by
    simp only [encAll, tv, t6, t7, t8]
  have t := encAll_append_fwd (encAll_append_fwd (encAll_append_fwd (encAll_append_fwd t1 m) t9) t10) t15
  simp only [ByteArray.append_assoc, ByteArray.append_empty] at t ⊢
  exact t

theorem suites_join {f : messages.ClientHelloFields} {s12 : Slice Std.U16} {c : ByteArray}
    (h : framed 2 (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) f.cipher_suites.val)
      (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) s12.val)
        (.ok (Tls.Spec.u16 0x00ff)))) = .ok c) :
    framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val))
      (f.cipher_suites.val ++ s12.val ++ [0x00ff#u16])) = .ok c := by
  obtain ⟨b, hb, _, _, _⟩ := framed_ok (by omega) (by omega) h
  obtain ⟨x, y, hx, hy, rfl, _⟩ := cat_ok hb
  obtain ⟨y1, y2, hy1, hy2, rfl, _⟩ := cat_ok hy
  have h3 : encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) [0x00ff#u16] = .ok y2 := by
    rw [← ok_inj hy2]; simp [encAll]
  rw [encAll_append_fwd (encAll_append_fwd hx hy1) h3, ByteArray.append_assoc, ← hb]
  exact h

/-- A ClientHello that `versions::hello::write_hello` can write, the specification encodes. -/
theorem dual_hello_fwd {f : messages.ClientHelloFields} {s12 : Slice Std.U16} {e : ByteArray}
    (hf : Floors f) (h : dualHelloE f s12 = .ok e) :
    Tls.Spec.encodeClientHello (dualHelloOf f s12) = .ok e := by
  unfold dualHelloE at h
  obtain ⟨t, x, ht, h0, rfl, _⟩ := cat_ok h
  obtain ⟨body, hb, hlt, rfl, _⟩ := framed_ok (by omega) (by omega) h0
  obtain ⟨v, y, hv, h1, q1, _⟩ := cat_ok hb
  obtain ⟨r, y, hr, h1, q2, _⟩ := cat_ok h1
  obtain ⟨s, y, hs, h1, q3, _⟩ := cat_ok h1
  obtain ⟨c, y, hc, h1, q4, _⟩ := cat_ok h1
  obtain ⟨m, z, hm, hx, q5, _⟩ := cat_ok h1
  obtain ⟨b, hbk, _, _, _⟩ := framed_ok (by omega) (by omega) hx
  have hblock := dual_block_fwd hf hbk
  rw [hbk] at hx
  have hc := suites_join hc
  have h8 : 8 ≤ b.size := by
    unfold dualBlockE at hbk
    obtain ⟨_, _, _, g, _, z1⟩ := cat_ok hbk
    obtain ⟨_, _, g1, g, _, z2⟩ := cat_ok g
    obtain ⟨_, _, g2, g, _, z3⟩ := cat_ok g
    obtain ⟨_, _, g3, g, _, z4⟩ := cat_ok g
    obtain ⟨_, _, g4, g, _, z5⟩ := cat_ok g
    obtain ⟨_, _, g5, g, _, z6⟩ := cat_ok g
    have l1 := congrArg ByteArray.size (ok_inj g1)
    have l2 := congrArg ByteArray.size (ok_inj g2)
    have l3 := congrArg ByteArray.size (ok_inj g3)
    have l4 := congrArg ByteArray.size (ok_inj g4)
    have l5 := congrArg ByteArray.size (ok_inj g5)
    rw [u16_size] at l1 l2 l4 l5
    rw [u8_size] at l3
    omega
  obtain ⟨rs, hrs, hrb⟩ := encAll_fwd (g := fun x => x) (spec := Tls.Spec.encodeExtension) _
    (fun _ _ _ h => h) hblock
  rw [List.map_id'] at hrs
  have hsuites : (f.cipher_suites.val ++ s12.val ++ [0x00ff#u16]).map (·.val) =
      f.cipher_suites.val.map (·.val) ++ s12.val.map (·.val) ++ [0x00ff] := by simp
  have hbody : Tls.Spec.encodeClientHelloBody (dualHelloOf f s12) = .ok body := by
    unfold Tls.Spec.encodeClientHelloBody
    simp only [show (dualHelloOf f s12).random.size = 32 from by simp [dualHelloOf], ne_eq,
      not_true_eq_false, ite_false]
    have hcs := codes_fwd hc (by decide) (show 2 ^ 16 - 2 ≤ 2 ^ 16 - 2 by omega)
      (by simp only [List.length_append]; have := hf.suites; omega)
    rw [hsuites] at hcs
    refine bind_ok_fwd (uint_fwd (by omega)) (bind_ok_fwd (vector_fwd hs (by decide) (by omega)
      (by omega) (by omega) (by simp [dualHelloOf])) (bind_ok_fwd hcs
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

/-- The ClientHello `versions::hello::write_hello` writes fits the buffer `versions::hello::encode`
allocates. -/
theorem dual_room_enough {f : messages.ClientHelloFields} {s12 : Slice Std.U16} {e : ByteArray}
    (h : dualHelloE f s12 = .ok e) : e.size ≤ roomOf f + 2 * s12.val.length + 14 := by
  unfold dualHelloE at h
  obtain ⟨_, _, a1, h, _, s1⟩ := cat_ok h
  obtain ⟨_, h, _, _, s2⟩ := framed_ok (by omega) (by omega) h
  obtain ⟨_, _, a3, h, _, s3⟩ := cat_ok h
  obtain ⟨_, _, a4, h, _, s4⟩ := cat_ok h
  obtain ⟨_, _, a5, h, _, s5⟩ := cat_ok h
  obtain ⟨_, _, a6, h, _, s6⟩ := cat_ok h
  obtain ⟨_, _, a7, h, _, s7⟩ := cat_ok h
  obtain ⟨_, h, _, _, s8⟩ := framed_ok (by omega) (by omega) h
  obtain ⟨_, b5, _, _, t5⟩ := framed_ok (by omega) (by omega) a5
  obtain ⟨_, b6, _, _, t6⟩ := framed_ok (by omega) (by omega) a6
  obtain ⟨_, b7, _, _, t7⟩ := framed_ok (by omega) (by omega) a7
  obtain ⟨_, _, u1, b6, _, v1⟩ := cat_ok b6
  obtain ⟨_, _, u2, u3, _, v2⟩ := cat_ok b6
  have c1 := congrArg ByteArray.size (ok_inj a1)
  have c3 := congrArg ByteArray.size (ok_inj a3)
  have c4 := congrArg ByteArray.size (ok_inj a4)
  have c5 := congrArg ByteArray.size (ok_inj b5)
  have c6 := encAll_size u16_len.size _ _ u1
  have c6' := encAll_size u16_len.size _ _ u2
  have c6'' := congrArg ByteArray.size (ok_inj u3)
  have c7 := congrArg ByteArray.size (ok_inj b7)
  rw [u8_size] at c1 c7
  rw [u16_size] at c3 c6''
  have zr : (bs f.random.val).size = 32 := by simp
  have zs : (bs f.session_id.val).size = 32 := by simp
  have zl : sumLen (fun _ : Std.U16 => 2) s12.val = 2 * s12.val.length := by
    unfold sumLen
    induction s12.val with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  unfold dualBlockE at h
  obtain ⟨_, _, e1, h, _, r1⟩ := cat_ok h
  obtain ⟨_, _, e2, h, _, r2⟩ := cat_ok h
  obtain ⟨_, _, e3, h, _, r3⟩ := cat_ok h
  obtain ⟨_, _, e4, h, _, r4⟩ := cat_ok h
  obtain ⟨_, _, e5, h, _, r5⟩ := cat_ok h
  obtain ⟨_, _, e5', h, _, r5'⟩ := cat_ok h
  obtain ⟨_, _, e6, h, _, r6⟩ := cat_ok h
  obtain ⟨_, _, e7, h, _, r7⟩ := cat_ok h
  obtain ⟨_, _, e8, h, _, r8⟩ := cat_ok h
  obtain ⟨_, _, e9, h, _, r9⟩ := cat_ok h
  obtain ⟨_, _, x1, h, _, w1⟩ := cat_ok h
  obtain ⟨_, _, x2, h, _, w2⟩ := cat_ok h
  obtain ⟨_, _, x3, h, _, w3⟩ := cat_ok h
  obtain ⟨_, _, x4, h, _, w4⟩ := cat_ok h
  obtain ⟨_, _, x5, h, _, w5⟩ := cat_ok h
  obtain ⟨_, _, e10, h, _, r10⟩ := cat_ok h
  have d2 := congrArg ByteArray.size (ok_inj e2)
  have d3 := congrArg ByteArray.size (ok_inj e3)
  have d4 := congrArg ByteArray.size (ok_inj e4)
  have d5 := congrArg ByteArray.size (ok_inj e5)
  have d5' := congrArg ByteArray.size (ok_inj e5')
  have y1 := congrArg ByteArray.size (ok_inj x1)
  have y2 := congrArg ByteArray.size (ok_inj x2)
  have y3 := congrArg ByteArray.size (ok_inj x3)
  have y4 := congrArg ByteArray.size (ok_inj x4)
  have y5 := congrArg ByteArray.size (ok_inj x5)
  have d11 := congrArg ByteArray.size (ok_inj h)
  rw [u16_size] at d2 d3 d5 d5' y1 y2 y4 y5
  rw [u8_size] at d4
  rw [bs_size] at y3
  simp only [List.length_cons, List.length_nil] at y3
  rw [ByteArray.size_empty] at d11
  obtain ⟨_, g6, k6⟩ := extE_size e6
  obtain ⟨_, g7, k7⟩ := extE_size e7
  obtain ⟨_, g8, k8⟩ := extE_size e8
  have g6 := encAll_size u16_len.size _ _ g6
  have g7 := encAll_size share_len.size _ _ g7
  have g8 := encAll_size u16_len.size _ _ g8
  have g1 : ∀ a, nameE f.server_name = .ok a → a.size ≤ 9 + optLen f.server_name := by
    intro a ha
    unfold nameE at ha; unfold optLen
    cases hf : f.server_name with
    | none => rw [hf] at ha; rw [← ok_inj ha]; simp
    | some s =>
      rw [hf] at ha
      obtain ⟨_, hb, hs⟩ := extE_size ha
      obtain ⟨_, _, hc, hd, _, hs2⟩ := cat_ok hb
      obtain ⟨_, he, _, _, hs3⟩ := framed_ok (by omega) (by omega) hd
      have := congrArg ByteArray.size (ok_inj hc)
      have q := congrArg ByteArray.size (ok_inj he)
      rw [u8_size] at this
      simp only [bs_size] at q
      simp only [Slice.length]; omega
  have g9 : ∀ a, alpnPartE f.alpn = .ok a →
      a.size ≤ 6 + sumLen (fun s : Slice Std.U8 => 1 + s.length) f.alpn.val := by
    intro a ha
    unfold alpnPartE at ha
    split at ha
    · rw [← ok_inj ha]; simp
    · obtain ⟨_, hb, hs⟩ := extE_size ha
      have := encAll_size name_len.size _ _ hb
      omega
  have g10 : ∀ a, cookiePartE f.cookie = .ok a → a.size ≤ 6 + optLen f.cookie := by
    intro a ha
    unfold cookiePartE at ha; unfold optLen
    cases hf : f.cookie with
    | none => rw [hf] at ha; rw [← ok_inj ha]; simp
    | some s =>
      rw [hf] at ha
      obtain ⟨_, hb, hs⟩ := extE_size ha
      have q := congrArg ByteArray.size (ok_inj hb)
      simp only [bs_size] at q
      simp only [Slice.length]; omega
  have g1 := g1 _ e1
  have g9 := g9 _ e9
  have g10 := g10 _ e10
  unfold roomOf
  omega

/-- The octets `versions::hello::write_hello` writes are the specification's, for every dual
ClientHello it encodes. -/
theorem dual_block_inv {f : messages.ClientHelloFields} {b : ByteArray}
    (h : encAll Tls.Spec.encodeExtension (dualExtensionsOf f) = .ok b) : dualBlockE f = .ok b := by
  unfold dualExtensionsOf at h
  obtain ⟨x1, e15, h, hc, q1⟩ := encAll_append _ h
  obtain ⟨x2, e10, h, hx10, q2⟩ := encAll_append _ h
  obtain ⟨x3, e9, h, ha, q3⟩ := encAll_append _ h
  obtain ⟨e1, x4, hn, h, q4⟩ := encAll_append _ h
  obtain ⟨v, x5, hv, h, q5⟩ := encAll_cons_inv h
  obtain ⟨e6, x6, hg, h, q6⟩ := encAll_cons_inv h
  obtain ⟨e7, x7, hk, h, q7⟩ := encAll_cons_inv h
  obtain ⟨e8, x8, hs, q9, q8⟩ := encAll_cons_inv h
  have q9 := ok_inj q9
  subst q1 q2 q3 q4 q5 q6 q7 q8 q9
  have p1 : nameE f.server_name = .ok e1 := by
    unfold nameE
    cases hf : f.server_name with
    | none => rw [hf] at hn; exact hn
    | some s =>
      rw [hf] at hn
      obtain ⟨a, b, ha, hb, rfl⟩ := encAll_cons_inv hn
      rw [← ok_inj hb, ByteArray.append_empty]; exact name_inv ha
  have p6 : codesE 10 f.groups = .ok e6 := by
    obtain ⟨d, hd, h⟩ := extension_inv hg
    unfold codesE; rw [codes_inv hd (by decide) (by decide)]; exact h
  have p7 : sharesE f.key_shares = .ok e7 := by
    obtain ⟨d, hd, h⟩ := extension_inv hk
    unfold sharesE
    rw [data_inv (fun _ _ => shares_inv) hd (by decide) (by decide)]; exact h
  have p8 : codesE 13 f.signature_schemes = .ok e8 := by
    obtain ⟨d, hd, h⟩ := extension_inv hs
    unfold codesE; rw [codes_inv hd (by decide) (by decide)]; exact h
  have p9 : alpnPartE f.alpn = .ok e9 := by
    unfold alpnPartE
    split
    · rename_i he; rw [ite_of_pos he] at ha; exact ha
    · rename_i he
      rw [ite_of_neg he] at ha
      obtain ⟨a, b, hx, hb, rfl⟩ := encAll_cons_inv ha
      obtain ⟨d, hd, h⟩ := extension_inv hx
      simp only [Tls.Spec.encodeExtensionData] at hd
      have hd := data_inv (enc := fun s : Slice Std.U8 => framed 1 (.ok (bs s.val)))
        (spec := Tls.Spec.Encoder.vector 1 255) (g := fun s : Slice Std.U8 => bs s.val)
        (fun x b hx => vector_inv hx (n := 1) (by decide) (by decide)) (floor := 2)
        (ceiling := 2 ^ 16 - 1) hd (by decide) (by decide)
      rw [← ok_inj hb, ByteArray.append_empty, hd]
      exact h
  have p15 : cookiePartE f.cookie = .ok e15 := by
    unfold cookiePartE
    cases hf : f.cookie with
    | none => rw [hf] at hc; exact hc
    | some c =>
      rw [hf] at hc
      obtain ⟨a, b, hx, hb, rfl⟩ := encAll_cons_inv hc
      obtain ⟨d, hd, h⟩ := extension_inv hx
      show cookieE (bs c.val) = _
      unfold cookieE
      rw [← ok_inj hb, ByteArray.append_empty, vector_inv hd (n := 2) (by decide) (by decide)]
      exact h
  have pv : v = Tls.Spec.u16 43 ++ Tls.Spec.u16 5 ++ Tls.Spec.u8 4 ++ Tls.Spec.u16 0x0304 ++
      Tls.Spec.u16 0x0303 := by
    have : Tls.Spec.encodeExtension (.supportedVersionsClient [0x0304, 0x0303]) = .ok
      (Tls.Spec.u16 43 ++ Tls.Spec.u16 5 ++ Tls.Spec.u8 4 ++ Tls.Spec.u16 0x0304 ++
        Tls.Spec.u16 0x0303) := by decide +kernel
    rw [this] at hv; exact (ok_inj hv).symm
  have p10 : e10 = Tls.Spec.u16 11 ++ Tls.Spec.u16 2 ++ bs [1#u8, 0#u8] ++
      (Tls.Spec.u16 23 ++ Tls.Spec.u16 0 ++ ByteArray.empty) ++ ByteArray.empty := by
    have : encAll Tls.Spec.encodeExtension [.opaque 11 (bs [1#u8, 0#u8]),
        .opaque 23 ByteArray.empty] = .ok (Tls.Spec.u16 11 ++ Tls.Spec.u16 2 ++ bs [1#u8, 0#u8] ++
          (Tls.Spec.u16 23 ++ Tls.Spec.u16 0 ++ ByteArray.empty) ++ ByteArray.empty) := by
      decide +kernel
    rw [this] at hx10; exact (ok_inj hx10).symm
  unfold dualBlockE
  rw [p1, p6, p7, p8, p9, p15, pv, p10]
  simp only [cat, ByteArray.append_assoc, ByteArray.append_empty]

theorem dual_hello_inv {f : messages.ClientHelloFields} {s12 : Slice Std.U16} {e : ByteArray}
    (h : Tls.Spec.encodeClientHello (dualHelloOf f s12) = .ok e) : dualHelloE f s12 = .ok e := by
  unfold Tls.Spec.encodeClientHello at h
  obtain ⟨body, hb, h⟩ := bind_ok_inv h
  unfold Tls.Spec.encodeHandshake at h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  obtain ⟨l, hl, h⟩ := bind_ok_inv h
  have h := pure_inv h
  have hlt : body.size < 256 ^ 3 := by
    by_contra hc
    unfold Tls.Spec.Encoder.uint at hl
    rw [ite_of_neg hc] at hl; cases hl
  have hB : cat (.ok (Tls.Spec.u16 0x0303))
      (cat (.ok (bs f.random.val)) (cat (framed 1 (.ok (bs f.session_id.val)))
      (cat (framed 2 (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) f.cipher_suites.val)
          (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) s12.val)
            (.ok (Tls.Spec.u16 0x00ff)))))
        (cat (framed 1 (.ok (Tls.Spec.u8 0))) (framed 2 (dualBlockE f)))))) = .ok body := by
    unfold Tls.Spec.encodeClientHelloBody at hb
    simp only [show (dualHelloOf f s12).random.size = 32 from by simp [dualHelloOf], ne_eq,
      not_true_eq_false, ite_false] at hb
    obtain ⟨v, hv, hb⟩ := bind_ok_inv hb
    obtain ⟨s, hs, hb⟩ := bind_ok_inv hb
    obtain ⟨c, hc, hb⟩ := bind_ok_inv hb
    obtain ⟨m, hm, hb⟩ := bind_ok_inv hb
    obtain ⟨x, hx, hb⟩ := bind_ok_inv hb
    have hb := pure_inv hb
    unfold Tls.Spec.encodeExtensions at hx
    obtain ⟨r, hr, hx⟩ := bind_ok_inv hx
    have hr : encAll Tls.Spec.encodeExtension (dualExtensionsOf f) = .ok (Tls.Spec.concatAll r) :=
      encAll_mapM (g := fun x => x) (fun _ _ h => h) _ r (by rw [List.map_id']; exact hr)
    have hsuites : (dualHelloOf f s12).cipherSuites =
        (f.cipher_suites.val ++ s12.val ++ [0x00ff#u16]).map (·.val) := by
      simp [dualHelloOf]
    rw [hsuites] at hc
    have hc := codes_inv hc (by decide) (by decide)
    have hsj : framed 2 (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) f.cipher_suites.val)
        (cat (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) s12.val)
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
    rw [dual_block_inv hr, show framed 2 (.ok (Tls.Spec.concatAll r)) = .ok x from
        vector_inv hx (n := 2) (by decide) (by decide),
      show framed 1 (.ok (bs f.session_id.val)) = .ok s from
        vector_inv hs (n := 1) (by decide) (by decide),
      show framed 1 (.ok (Tls.Spec.u8 0)) = .ok m from
        vector_inv hm (n := 1) (by decide) (by decide), hsj]
    simp only [cat]
    rw [← hb, ← uint_inv hv]
    simp only [ByteArray.append_assoc]
    rfl
  unfold dualHelloE
  rw [hB, framed_eq hlt]
  simp only [cat]
  rw [← h, ← uint_inv ht, ← uint_inv hl, ByteArray.append_assoc]
  rfl

/-! ## The buffer comes back -/

set_option maxHeartbeats 4000000 in
theorem dual_extensions_back (w : codec.Writer) (f : messages.ClientHelloFields) :
    BackR (versions.hello.extensions w f) := by
  unfold versions.hello.extensions
  backs_long

macro_rules | `(tactic| back_known) => `(tactic| exact dual_extensions_back _ _)

macro_rules | `(tactic| back_known) => `(tactic| exact entries_back u16_entry.back _ _)

set_option maxHeartbeats 2000000 in
theorem dual_write_hello_back (w : codec.Writer) (f : messages.ClientHelloFields)
    (s12 : Slice Std.U16) : BackR (versions.hello.write_hello w f s12) := by
  unfold versions.hello.write_hello
  backs_long

/-- `versions::hello::encode`: what it returns, the specification encodes. -/
theorem dual_encode_spec (f : messages.ClientHelloFields) (s12 : Slice Std.U16) (hf : Floors f)
    (hroom : roomOf f ≤ 100000) (h12 : s12.length ≤ 6) :
    versions.hello.encode f s12 ⦃ r => match r with
      | .Ok ch => Tls.Spec.encodeClientHello (dualHelloOf f s12) = .ok (bs ch.val)
      | .Err e => e = .Config ∧ ∀ c, Tls.Spec.encodeClientHello (dualHelloOf f s12) ≠ .ok c ⦄ := by
  have z0 : (0#usize).val = 0 := by simp
  have hmax : tls12.handshake.MAX_SUITES_12 = 6#usize := by
    simp only [tls12.handshake.MAX_SUITES_12, tls12.CipherSuite12.ALL]; rfl
  unfold versions.hello.encode
  simp only [hmax]
  step
  step with room_spec f (by have : 100000 ≤ Usize.max := by scalar_tac
                            omega) as ⟨n, hn⟩
  simp only [versions.hello.EXTRA, versions.hello.EXTRA_SUITES, versions.hello.EXTRA_VERSION,
    versions.hello.EXTRA_EXTENSIONS, hmax]
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  step as ⟨x3, hx3⟩
  step as ⟨x4, hx4⟩
  step as ⟨m, hm⟩
  step as ⟨t, ht⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 t as ⟨buf, hbuf⟩
  simp only [alloc.vec.Vec.deref_mut, codec.Writer.new, bind_ok, uncurry_apply_pair, lift]
  have hWW : WWf { out := buf.slice, len := 0#usize } := by unfold WWf; simp
  obtain ⟨x, hx, hE, -⟩ := ChecksP.ok_of_spec (dual_write_hello_spec _ f s12 hWW)
  have hback := dual_write_hello_back _ f s12 x hx
  rw [hx]
  obtain ⟨r, w1, b⟩ := x
  simp only [bind_ok, uncurry_apply_pair]
  cases r with
  | Err e =>
    simp only [core.result.Result.is_err, bind_ok]
    rw [if_pos trivial, WP.spec_ok]
    refine ⟨rfl, fun c hc => ?_⟩
    have hi := dual_hello_inv hc
    have h1 := hE _ hi
    have h2 := dual_room_enough hi
    have h3 : s12.val.length ≤ 6 := h12
    have hbl : buf.slice.val = List.replicate t.val 0#u8 := hbuf
    unfold room at h1
    simp only [Slice.length] at h1
    rw [hbl, List.length_replicate] at h1
    have : (0#usize : Std.Usize).val = 0 := by simp
    omega
  | Ok a =>
    obtain ⟨e, he, hst⟩ := hE
    simp only [core.result.Result.is_err, Bool.false_eq_true, if_false, codec.Writer.impl.len,
      alloc.vec.Vec.truncate, bind_ok, WP.spec_ok]
    have hch : bs (w1.out.val.take w1.len.val) = e := by
      have := hst.held
      simp only [wr, z0, List.take_zero, bs_nil, ByteArray.empty_append] at this
      exact this
    have hb : (b w1).out = w1.out := hback w1
    have hval : (alloc.vec.Vec.from (List.take w1.len.val (b w1).out.val) (by
        have := (b w1).out.property; simp only [List.length_take]; omega)).val =
        w1.out.val.take w1.len.val := by rw [alloc.vec.Vec.from_val, hb]
    rw [dual_hello_fwd hf he, ← hch]
    exact congrArg (fun l => Except.ok (bs l)) hval.symm

end TlsClient.EncodeP
