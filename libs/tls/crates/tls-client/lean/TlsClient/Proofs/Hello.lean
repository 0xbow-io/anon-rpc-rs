import TlsClient.Proofs.Encode

/-!
# What surrounds the ClientHello encoder

The extension types the client records as offered are the types of the extensions it writes, and
the buffer it allocates holds every ClientHello the specification encodes.
-/

namespace TlsClient.EncodeP

open Aeneas Aeneas.Std Result ControlFlow Tls.Spec tls_client CodecP MessageP ChecksP

theorem offered_spec (f : messages.ClientHelloFields) :
    messages.offered_extensions f ⦃ (out, n) =>
      n.val ≤ 7 ∧ (out.val.take n.val).map (·.val) = (extensionsOf f).map ExtensionValue.type ⦄ := by
  unfold messages.offered_extensions extensionsOf
  rw [is_empty_ok]
  cases hn : f.server_name <;> cases hc : f.cookie <;> by_cases ha : f.alpn.val = [] <;>
    simp only [core.option.Option.is_some, Bool.false_eq_true, ite_true, ite_false, bind_ok, ha,
      decide_true, decide_false, lift]
  all_goals (step*)
  all_goals subst_vars
  all_goals simp_all [ExtensionValue.type, ExtensionType.serverName, ExtensionType.supportedVersions,
    ExtensionType.supportedGroups, ExtensionType.keyShare, ExtensionType.signatureAlgorithms,
    ExtensionType.alpn, ExtensionType.cookie, messages.extension_type.SERVER_NAME,
    messages.extension_type.SUPPORTED_VERSIONS, messages.extension_type.SUPPORTED_GROUPS,
    messages.extension_type.KEY_SHARE, messages.extension_type.SIGNATURE_ALGORITHMS,
    messages.extension_type.ALPN, messages.extension_type.COOKIE, List.replicate]

/-! ## The buffer's length -/

/-- What an entry's `written_len` returns. -/
structure LenOk {T : Type} (E : messages.Entry T) (enc : T → Except EncodeError ByteArray)
    (len : T → Nat) : Prop where
  run : ∀ t, len t ≤ Usize.max → E.written_len t ⦃ n => n.val = len t ⦄
  size : ∀ t b, enc t = .ok b → b.size = len t

def sumLen {T : Type} (len : T → Nat) (l : List T) : Nat := (l.map len).sum

theorem encAll_size {T : Type} {enc : T → Except EncodeError ByteArray} {len : T → Nat}
    (hs : ∀ t b, enc t = .ok b → b.size = len t) : ∀ (l : List T) (b : ByteArray),
    encAll enc l = .ok b → b.size = sumLen len l
  | [], b, h => by rw [← ok_inj h]; rfl
  | x :: xs, b, h => by
    obtain ⟨a, c, ha, hc, rfl⟩ := encAll_cons_inv h
    rw [ByteArray.size_append, hs x a ha, encAll_size hs xs c hc]; simp [sumLen]

theorem sumLen_append {T : Type} (len : T → Nat) (a b : List T) :
    sumLen len (a ++ b) = sumLen len a + sumLen len b := by
  unfold sumLen; rw [List.map_append, List.sum_append]

theorem sumLen_take {T : Type} (len : T → Nat) (l : List T) (n : Nat) :
    sumLen len (l.take n) ≤ sumLen len l := by
  conv_rhs => rw [← List.take_append_drop n l, sumLen_append]
  exact Nat.le_add_right _ _

theorem entries_len_spec {T : Type} {E : messages.Entry T} {enc : T → Except EncodeError ByteArray}
    {len : T → Nat} (h : LenOk E enc len) (l : Slice T) (hb : sumLen len l.val ≤ Usize.max) :
    messages.entries_len E l ⦃ n => n.val = sumLen len l.val ⦄ := by
  unfold messages.entries_len messages.entries_len_loop
  apply loop.spec_decr_nat (fun s : Std.Usize × Std.Usize => l.length - s.2.val)
    (fun s => s.2.val ≤ l.length ∧ s.1.val = sumLen len (l.val.take s.2.val))
  · rintro ⟨n, i⟩ ⟨hi, hn⟩
    simp only [uncurry_apply_pair]
    unfold messages.entries_len_loop.body
    simp only
    split
    · rename_i hlt
      have hlt' : i.val < l.val.length := by scalar_tac
      step as ⟨t, ht⟩
      have hk : sumLen len (l.val.take (i.val + 1)) = sumLen len (l.val.take i.val) + len t := by
        rw [List.take_succ_eq_append_getElem hlt', ht, sumLen_append]; simp [sumLen]
      have hle := sumLen_take len l.val (i.val + 1)
      apply WP.spec_bind (h.run t (by omega))
      intro m hmv
      step as ⟨n1, hn1⟩
      step as ⟨i1, hi1⟩
      simp only [Slice.length] at *
      refine ⟨by omega, ?_, by omega⟩
      rw [hi1, hk]; omega
    · rw [WP.spec_ok]
      simp only at hn ⊢
      rw [hn, List.take_of_length_le (by scalar_tac)]
  · exact ⟨Nat.zero_le _, by simp [sumLen]⟩

theorem u16_len : LenOk U16.Insts.Tls_clientMessagesEntry
    (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) (fun _ => 2) where
  run := by
    intro t _
    show U16.Insts.Tls_clientMessagesEntry.written_len t ⦃ _ ⦄
    unfold U16.Insts.Tls_clientMessagesEntry.written_len
    rw [WP.spec_ok]; rfl
  size := by intro t b h; rw [← ok_inj h, u16_size]

theorem name_len : LenOk Shared0SliceU8.Insts.Tls_clientMessagesEntry
    (fun s : Slice Std.U8 => framed 1 (.ok (bs s.val))) (fun s => 1 + s.length) where
  run := by
    intro t h
    show Shared0SliceU8.Insts.Tls_clientMessagesEntry.written_len t ⦃ _ ⦄
    unfold Shared0SliceU8.Insts.Tls_clientMessagesEntry.written_len
    step as ⟨n, hn⟩
    rw [hn]; simp
  size := by
    intro t b h
    obtain ⟨_, hb, _, _, hs⟩ := framed_ok (by omega) (by omega) h
    rw [hs, ← ok_inj hb]; simp

theorem share_len : LenOk messages.KeyShareEntry.Insts.Tls_clientMessagesEntry shareE
    (fun k => 4 + k.key_exchange.length) where
  run := by
    intro t h
    show messages.KeyShareEntry.Insts.Tls_clientMessagesEntry.written_len t ⦃ _ ⦄
    unfold messages.KeyShareEntry.Insts.Tls_clientMessagesEntry.written_len
    step as ⟨n, hn⟩
    rw [hn]; simp
  size := by
    intro t b h
    obtain ⟨_, _, ha, hb, _, hs⟩ := cat_ok h
    obtain ⟨_, hc, _, _, hs'⟩ := framed_ok (by omega) (by omega) hb
    rw [← ok_inj ha, u16_size, hs', ← ok_inj hc] at hs
    rw [hs]; simp; omega

def optLen (o : Option (Slice Std.U8)) : Nat :=
  match o with
  | none => 0
  | some s => s.length

theorem optional_len_spec (o : Option (Slice Std.U8)) :
    messages.optional_len o ⦃ n => n.val = optLen o ⦄ := by
  unfold messages.optional_len optLen
  cases o <;> simp

/-- The room a ClientHello with these fields is given. -/
def roomOf (f : messages.ClientHelloFields) : Nat :=
  128 + optLen f.server_name + sumLen (fun _ => 2) f.cipher_suites.val +
    sumLen (fun _ => 2) f.groups.val +
    sumLen (fun k => 4 + k.key_exchange.length) f.key_shares.val +
    sumLen (fun _ => 2) f.signature_schemes.val +
    sumLen (fun s : Slice Std.U8 => 1 + s.length) f.alpn.val + optLen f.cookie

theorem room_spec (f : messages.ClientHelloFields) (h : roomOf f ≤ Usize.max) :
    messages.client_hello_room f ⦃ n => n.val = roomOf f ⦄ := by
  have hfix : messages.CLIENT_HELLO_FIXED.val = 128 := by simp [messages.CLIENT_HELLO_FIXED]
  unfold roomOf at h ⊢
  unfold messages.client_hello_room
  apply WP.spec_bind (optional_len_spec _); intro i h0
  step as ⟨i1, h1⟩
  apply WP.spec_bind (entries_len_spec u16_len _ (by omega)); intro i2 h2
  step as ⟨i3, h3⟩
  apply WP.spec_bind (entries_len_spec u16_len _ (by omega)); intro i4 h4
  step as ⟨i5, h5⟩
  apply WP.spec_bind (entries_len_spec share_len _ (by omega)); intro i6 h6
  step as ⟨i7, h7⟩
  apply WP.spec_bind (entries_len_spec u16_len _ (by omega)); intro i8 h8
  step as ⟨i9, h9⟩
  apply WP.spec_bind (entries_len_spec name_len _ (by omega)); intro i10 h10
  step as ⟨i11, h11⟩
  apply WP.spec_bind (optional_len_spec _); intro i12 h12
  step as ⟨i13, h13⟩
  omega

theorem extE_size {t : Nat} {E : Except EncodeError ByteArray} {e : ByteArray}
    (h : extE t (framed 2 E) = .ok e) : ∃ b, E = .ok b ∧ e.size = 6 + b.size := by
  obtain ⟨_, _, ha, hb, _, hs⟩ := cat_ok h
  obtain ⟨_, hc, _, _, hs2⟩ := framed_ok (by omega) (by omega) hb
  obtain ⟨b, hd, _, _, hs3⟩ := framed_ok (by omega) (by omega) hc
  have := congrArg ByteArray.size (ok_inj ha)
  rw [u16_size] at this
  exact ⟨b, hd, by omega⟩

/-- The buffer is never too short: every ClientHello that has an encoding fits in it. -/
theorem room_enough {f : messages.ClientHelloFields} {e : ByteArray} (h : helloE f = .ok e) :
    e.size ≤ roomOf f := by
  unfold helloE at h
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
  have c1 := congrArg ByteArray.size (ok_inj a1)
  have c3 := congrArg ByteArray.size (ok_inj a3)
  have c4 := congrArg ByteArray.size (ok_inj a4)
  have c5 := congrArg ByteArray.size (ok_inj b5)
  have c6 := encAll_size u16_len.size _ _ b6
  have c7 := congrArg ByteArray.size (ok_inj b7)
  rw [u8_size] at c1 c7
  rw [u16_size] at c3
  have zr : (bs f.random.val).size = 32 := by simp
  have zs : (bs f.session_id.val).size = 32 := by simp
  unfold blockE at h
  obtain ⟨_, _, e1, h, _, r1⟩ := cat_ok h
  obtain ⟨_, _, e2, h, _, r2⟩ := cat_ok h
  obtain ⟨_, _, e3, h, _, r3⟩ := cat_ok h
  obtain ⟨_, _, e4, h, _, r4⟩ := cat_ok h
  obtain ⟨_, _, e5, h, _, r5⟩ := cat_ok h
  obtain ⟨_, _, e6, h, _, r6⟩ := cat_ok h
  obtain ⟨_, _, e7, h, _, r7⟩ := cat_ok h
  obtain ⟨_, _, e8, h, _, r8⟩ := cat_ok h
  obtain ⟨_, _, e9, h, _, r9⟩ := cat_ok h
  obtain ⟨_, _, e10, h, _, r10⟩ := cat_ok h
  have d2 := congrArg ByteArray.size (ok_inj e2)
  have d3 := congrArg ByteArray.size (ok_inj e3)
  have d4 := congrArg ByteArray.size (ok_inj e4)
  have d5 := congrArg ByteArray.size (ok_inj e5)
  have d11 := congrArg ByteArray.size (ok_inj h)
  rw [u16_size] at d2 d3 d5
  rw [u8_size] at d4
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

end TlsClient.EncodeP
