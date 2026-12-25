import TlsClient.Proofs.Shares

/-!
# The second ClientHello's repeated shares (RFC 9846 section 4.2.2)

`copy_publics` reads the public values back from the first ClientHello's octets.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.EncodeP

/-- Where the first `KeyShareEntry` sits in the ClientHello's octets. -/
theorem shares_slice {f : messages.ClientHelloFields} {e : ByteArray} {n : Nat}
    (h : helloE f = .ok e) (hn : SharesAt f n) :
    ∃ q s post, encAll shareE f.key_shares.val = .ok s ∧ e = q ++ s ++ post ∧ q.size = n := by
  obtain ⟨p, c, ⟨a, b, ha, hb, hp⟩, hc, hn⟩ := hn
  unfold helloE at h
  obtain ⟨t, x, ht, h, q0, _⟩ := cat_ok h
  obtain ⟨body, hbody, _, q1, _⟩ := framed_ok (by omega) (by omega) h
  obtain ⟨v, y, hv, h, q2, _⟩ := cat_ok hbody
  obtain ⟨r, y, hr, h, q3, _⟩ := cat_ok h
  obtain ⟨si, y, hsi, h, q4, _⟩ := cat_ok h
  obtain ⟨c', y, hc', h, q5, _⟩ := cat_ok h
  obtain ⟨m, z, hm, h, q6, _⟩ := cat_ok h
  obtain ⟨bl, hbl, _, q7, _⟩ := framed_ok (by omega) (by omega) h
  obtain rfl : c = c' := by rw [hc] at hc'; exact ok_inj hc'
  unfold blockE at hbl
  obtain ⟨e1, x1, p1, h, r1, _⟩ := cat_ok hbl
  obtain ⟨c1, x2, u1, h, r2, _⟩ := cat_ok h
  obtain ⟨c2, x3, u2, h, r3, _⟩ := cat_ok h
  obtain ⟨c3, x4, u3, h, r4, _⟩ := cat_ok h
  obtain ⟨c4, x5, u4, h, r5, _⟩ := cat_ok h
  obtain ⟨e6, x6, p6, h, r6, _⟩ := cat_ok h
  obtain ⟨e7, x7, p7, h, r7, _⟩ := cat_ok h
  obtain rfl : a = e1 := by rw [ha] at p1; exact ok_inj p1
  obtain rfl : b = e6 := by rw [hb] at p6; exact ok_inj p6
  unfold sharesE extE at p7
  obtain ⟨t7, d7, w1, h7, r8, _⟩ := cat_ok p7
  obtain ⟨d8, h8, _, r9, _⟩ := framed_ok (by omega) (by omega) h7
  obtain ⟨s, hs, _, r10, _⟩ := framed_ok (by omega) (by omega) h8
  obtain ⟨_, k1, _, k2, k3⟩ := framed_ok (by omega) (by omega) hsi
  obtain ⟨_, k4, _, k5, k6⟩ := framed_ok (by omega) (by omega) hm
  have z2 : ∀ x, (Tls.Spec.uintBytes 2 x).size = 2 := fun x => uintBytes_size _ _ (by omega) (by omega)
  have z3 : ∀ x, (Tls.Spec.uintBytes 3 x).size = 3 := fun x => uintBytes_size _ _ (by omega) (by omega)
  refine ⟨t ++ Tls.Spec.uintBytes 3 body.size ++ v ++ r ++ si ++ c ++ m ++
    Tls.Spec.uintBytes 2 bl.size ++ a ++ c1 ++ c2 ++ c3 ++ c4 ++ b ++ t7 ++
    Tls.Spec.uintBytes 2 d8.size ++ Tls.Spec.uintBytes 2 s.size, s, x7, hs, ?_, ?_⟩
  · generalize Tls.Spec.uintBytes 3 body.size = n1 at *
    generalize Tls.Spec.uintBytes 2 bl.size = n2 at *
    generalize Tls.Spec.uintBytes 2 d8.size = n3 at *
    generalize Tls.Spec.uintBytes 2 s.size = n4 at *
    rw [q0, q1, q2, q3, q4, q5, q6, q7, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    simp only [ByteArray.append_assoc]
  · have l1 := congrArg ByteArray.size (ok_inj ht)
    have l2 := congrArg ByteArray.size (ok_inj hv)
    have l3 := congrArg ByteArray.size (ok_inj hr)
    have l4 := congrArg ByteArray.size (ok_inj k1)
    have l5 := congrArg ByteArray.size (ok_inj k4)
    have l6 := congrArg ByteArray.size (ok_inj u1)
    have l7 := congrArg ByteArray.size (ok_inj u2)
    have l8 := congrArg ByteArray.size (ok_inj u3)
    have l9 := congrArg ByteArray.size (ok_inj u4)
    have l10 := congrArg ByteArray.size (ok_inj w1)
    rw [u8_size] at l1 l5 l8
    rw [u16_size] at l2 l6 l7 l9 l10
    have l3 : 32 = r.size := by rw [← l3]; simp
    rw [← l4, show (bs f.session_id.val).size = 32 by simp] at k3
    rw [hn, hp]
    simp only [ByteArray.size_append, z2, z3, u16_size, u8_size]
    omega

theorem two_bytes (x : Nat) : (Tls.Spec.uintBytes 2 x).data.toList =
    [UInt8.ofNat (x / 256), UInt8.ofNat x] := by
  simp [Tls.Spec.uintBytes, Array.range_succ]

/-- The two octets of a length, read back. -/
theorem two_bytes_val {a b : Std.U8} {x : Nat} (hx : x < 65536)
    (h : [w8 a, w8 b] = [UInt8.ofNat (x / 256), UInt8.ofNat x]) : a.val * 256 + b.val = x := by
  simp only [List.cons.injEq, and_true] at h
  have h1 := congrArg UInt8.toNat h.1
  have h2 := congrArg UInt8.toNat h.2
  simp only [w8_toNat, UInt8.toNat_ofNat'] at h1 h2
  omega

/-- The client's copy of one entry: its length, then its octets. -/
theorem entry_at {ch : List Std.U8} {at_ : Nat} {k : messages.KeyShareEntry} {rest : ByteArray}
    (hl : k.key_exchange.val.length < 65536) {s : ByteArray} (hs : shareE k = .ok s)
    (h : bs (ch.drop at_) = s ++ rest) :
    at_ + 4 + k.key_exchange.val.length ≤ ch.length ∧
    (ch[at_ + 2]!).val * 256 + (ch[at_ + 3]!).val = k.key_exchange.val.length ∧
    (ch.drop (at_ + 4)).take k.key_exchange.val.length = k.key_exchange.val ∧
    bs (ch.drop (at_ + 4 + k.key_exchange.val.length)) = rest := by
  obtain ⟨g, d, hg, hd, q, _⟩ := cat_ok hs
  obtain ⟨x, hx, _, q2, _⟩ := framed_ok (by omega) (by omega) hd
  have hx := ok_inj hx
  have hg := ok_inj hg
  subst hx hg q2 q
  have hmap : (ch.drop at_).map w8 = (Tls.Spec.uintBytes 2 k.group.val).data.toList ++
      ((Tls.Spec.uintBytes 2 k.key_exchange.val.length).data.toList ++
        (k.key_exchange.val.map w8 ++ rest.data.toList)) := by
    have := congrArg (fun b : ByteArray => b.data.toList) h
    simpa [bs_data, Tls.Spec.u16, List.append_assoc, ByteArray.toList_data_append] using this
  rw [two_bytes, two_bytes] at hmap
  have hlen : ch.length - at_ = 4 + k.key_exchange.val.length + rest.size := by
    have := congrArg List.length hmap
    simp at this
    rw [this]; omega
  have hinj : Function.Injective w8 := fun a b h => w8_inj a b h
  have e2 : ch[at_ + 2]! = (ch.drop at_)[2]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  have e3 : ch[at_ + 3]! = (ch.drop at_)[3]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  rw [e2, e3, ← List.drop_drop, show at_ + 4 + k.key_exchange.val.length =
    at_ + (4 + k.key_exchange.val.length) by omega, ← List.drop_drop, ← List.drop_drop]
  refine ⟨by omega, ?_⟩
  generalize ch.drop at_ = t at *
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
    simp only [List.map_nil, List.map_cons, List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, false_and, and_false] at hmap
  obtain ⟨-, -, hc, hd, hl'⟩ := hmap
  refine ⟨two_bytes_val hl (by simp [hc, hd]), ?_, ?_⟩
  · have := congrArg (List.take k.key_exchange.val.length) hl'
    rw [List.take_left' (by simp), ← List.map_take] at this
    exact hinj.list_map this
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    have := congrArg (List.drop k.key_exchange.val.length) hl'
    rw [List.drop_left' (by simp), ← List.map_drop] at this
    rw [← this, bs_data]; rfl

theorem be16_val (a b : Std.U8) (i4 : Std.Usize) (h4 : i4.val = a.val <<< 8 % Usize.size) :
    (i4 ||| core.convert.num.FromUsizeU8.from b).val = a.val * 256 + b.val := by
  have ha : a.val < 256 := a.hBounds
  have hb : b.val < 2 ^ 8 := b.hBounds
  have hm : 65536 ≤ Usize.size := by simp [Usize.size, Usize.numBits]; scalar_tac
  rw [UScalar.val_or, h4, core.convert.num.FromUsizeU8.from_val_eq,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt hb,
    Nat.shiftLeft_eq]

/-- `copy_publics` reads each share of the ClientHello back. -/
theorem copy_publics_spec (ch : Slice Std.U8) (offer : handshake.OfferData)
    (ks : List messages.KeyShareEntry) (hn : offer.n_shares.val = ks.length) (h3 : ks.length ≤ 3)
    (hl : ∀ k ∈ ks, k.key_exchange.val.length ≤ 1665) (at_ : Std.Usize)
    {s post : ByteArray} (hs : encAll shareE ks = .ok s) (h : bs (ch.val.drop at_.val) = s ++ post)
    (hat : at_.val ≤ ch.val.length) (publics : handshake.Publics)
    (hlens : LensOk publics) :
    handshake.copy_publics ch at_ offer publics ⦃ p =>
      PubsAt p (ks.map fun k => bs k.key_exchange.val) ⦄ := by
  unfold handshake.copy_publics handshake.copy_publics_loop
  have hk3 : group.MAX_KEY_SHARES.val = 3 := by simp [group.MAX_KEY_SHARES]
  apply loop.spec_decr_nat
    (fun x : handshake.Publics × Std.Usize × Std.Usize × Bool => offer.n_shares.val - x.2.2.1.val)
    (fun x => x.2.2.2 = true ∧ x.2.2.1.val ≤ ks.length ∧ x.2.1.val ≤ ch.val.length ∧
      PubsAt x.1 ((ks.take x.2.2.1.val).map fun k => bs k.key_exchange.val) ∧
      ∃ s', encAll shareE (ks.drop x.2.2.1.val) = .ok s' ∧
        bs (ch.val.drop x.2.1.val) = s' ++ post)
  · rintro ⟨pu, at', i, fits⟩ ⟨rfl, hi, ha', hp, s', hs', hb⟩
    dsimp only at hi ha' hp hs' hb ⊢
    unfold handshake.copy_publics_loop.body
    simp only [ite_true]
    split
    · rename_i hlt
      have hlt' : i.val < ks.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt'] at hs'
      obtain ⟨x, y, hx, hy, rfl⟩ := encAll_cons_inv hs'
      rw [ByteArray.append_assoc] at hb
      have hkl := hl _ (List.getElem_mem hlt')
      obtain ⟨b1, b2, b3, b4⟩ := entry_at (by omega) hx hb
      generalize hk : ks[i.val] = k at *
      have hcl : ch.val.length ≤ Usize.max := by scalar_tac
      have hm : i < group.MAX_KEY_SHARES := by scalar_tac
      simp only [hm, ite_true]
      step as ⟨i0, hi0⟩
      have hf1 : (i0 ≤ Slice.len ch) = True := by
        simp only [eq_iff_iff, iff_true]; scalar_tac
      simp only [hf1, decide_true, ite_true]
      step as ⟨i1, hi1⟩
      step with Slice.index_usize_spec ch i1 (by simp only [Slice.length]; omega) as ⟨i2, hi2⟩
      simp only [lift, bind_ok]
      step with Usize.ShiftLeft_IScalar_spec (core.convert.num.FromUsizeU8.from i2) 8#i32
        (by decide) (by
          rcases System.Platform.numBits_eq with h | h <;> simp [h]) as ⟨i4, hi4, _⟩
      step as ⟨i5, hi5⟩
      step with Slice.index_usize_spec ch i5 (by simp only [Slice.length]; omega) as ⟨i6, hi6⟩
      have hn' := be16_val i2 i6 i4 (by rw [hi4, core.convert.num.FromUsizeU8.from_val_eq])
      generalize (i4 ||| core.convert.num.FromUsizeU8.from i6) = n at *
      have hnl : n.val = k.key_exchange.val.length := by
        rw [hn', hi2, hi6, ← b2, getElem!_pos ch.val (at'.val + 2) (by omega),
          getElem!_pos ch.val (at'.val + 3) (by omega)]
        simp only [hi1, hi5]
      have h1665 : (1665#usize).val = 1665 := by simp
      unfold group.MAX_CLIENT_SHARE
      step as ⟨i7, hi7⟩
      have hm2 : n ≤ i7 := by scalar_tac
      simp only [hm2, ite_true]
      step as ⟨j8, hj8⟩
      step as ⟨j9, hj9⟩
      have hf2 : (j9 ≤ Slice.len ch) = True := by
        simp only [eq_iff_iff, iff_true]; scalar_tac
      simp only [hf2, decide_true, ite_true]
      step as ⟨a, back, ha, hback⟩
      step as ⟨s, back1, hs1, hsl, hback1⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨s1, hs1⟩
      step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1
        (by omega) as ⟨s2, hs2⟩
      step as ⟨a1, ha1⟩
      step as ⟨i10, hi10⟩
      step as ⟨at1, hat1⟩
      step as ⟨i11, hi11⟩
      have hs1' : s1.val = k.key_exchange.val := by
        rw [hs1, hi9, hi8]; simp only [List.slice, Nat.add_sub_cancel_left]
        rw [hnl]; exact b3
      have hal : a.val.length = 1665 := by rw [a.property]; exact h1665
      have hcopy : bs ((back1 s2).val.take n.val) = bs k.key_exchange.val := by
        rw [hback1, hs2, hs1', front_take hnl.symm (by omega)]
      have hsnoc := pubs_snoc hp (i := i) (by simp; omega) (by omega) (back1 s2) n (by omega)
      rw [hcopy, ← hback, ← ha1] at hsnoc
      have hp2 : (ks.take i11.val).map (fun k => bs k.key_exchange.val) =
          (ks.take i.val).map (fun k => bs k.key_exchange.val) ++ [bs k.key_exchange.val] := by
        rw [hi11, List.take_succ_eq_append_getElem hlt', List.map_append, hk]; rfl
      rw [hp2]
      refine ⟨by omega, by omega, hsnoc, ⟨y, by rw [hi11]; exact hy, ?_⟩, by omega⟩
      rw [show at1.val = at'.val + 4 + k.key_exchange.val.length by omega]; exact b4
    · have : i.val = ks.length := by scalar_tac
      rw [WP.spec_ok]
      rw [this, List.take_of_length_le (le_refl _)] at hp
      exact hp
  · refine ⟨rfl, by simp, hat, ⟨hlens, by simp, fun j hj => ?_⟩, s, by simpa using hs, h⟩
    simp at hj

end TlsClient.SessionP
