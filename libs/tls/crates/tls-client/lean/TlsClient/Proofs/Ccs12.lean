import TlsClient.Proofs.Protect12
import TlsClient.Proofs.Records

/-!
# The TLS 1.2 client's record reading and ChangeCipherSpec (RFC 5246 sections 6.1, 6.2 and 7.1)

`Connection12::open` against `Tls.Spec.Tls12.openRecord12`, and `change_cipher_spec` against
`Tls.Spec.Tls12.onChangeCipherSpec`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Ccs12P

open TlsClient.CodecP TlsClient.RecordP TlsClient.ProtectP TlsClient.Protect12P
open Tls.Spec.Tls12 (RecordAead)

variable {P H K E D : Type}

/-- `ecc_field::dit::holds()` returns true: the CPU runs with data-independent timing, or has no
such mode. The Rust asserts it before secret-dependent work; the extraction leaves it opaque, so
the theorems that reach the assertion take it as a premise about the machine. -/
def DitHolds : Prop := ecc_field.dit.dit_state.holds = ok true

/-- The read state `r` is the specification's `keys`: none before the server's ChangeCipherSpec,
then the AEAD, key, fixed IV and next sequence number. -/
def KeysRep (I : provider.RecordKey K) :
    Option (tls12.record.Protection12 K) → Option (RecordAead × ByteArray × ByteArray × Nat) → Prop
  | none, none => True
  | some p, some (a, key, iv, seq) => ∃ base, ProtRep12 I a key iv base seq p
  | _, _ => False

/-- The read state after a record is read: a protected record uses its sequence number. -/
def nextKeys (keys : Option (RecordAead × ByteArray × ByteArray × Nat)) (r : Tls.Spec.Record) :
    Option (RecordAead × ByteArray × ByteArray × Nat) :=
  match keys with
  | none => none
  | some (a, key, iv, seq) =>
    if r.type = Tls.Spec.ContentType.changeCipherSpec.code then some (a, key, iv, seq)
    else some (a, key, iv, seq + 1)

theorem plain_eq (r : Tls.Spec.Record) : Tls.Spec.Tls12.plainRecord12 r =
    match (Tls.Spec.ContentType.ofCode? r.type).filter (· ≠ .invalid) with
    | some t => .ok (t, r.fragment)
    | none => .error .unexpectedMessage := by
  unfold Tls.Spec.Tls12.plainRecord12
  rw [contentType_eq]
  cases (Tls.Spec.ContentType.ofCode? r.type).filter (· ≠ .invalid) <;> rfl

/-- `Connection12::open`: `openRecord12` of the one record in `rx`, for a record whose length
`take` has bounded. The content is in `rx` at the offset returned. -/
theorem open_spec12c {inst : prf.PrfProvider P H K E D} (hdit : DitHolds)
    (c : tls12.connection.Connection12 P H K E D)
    (keys : Option (RecordAead × ByteArray × ByteArray × Nat))
    (hk : KeysRep inst.providerProviderInst.RecordKeyInst c.read keys)
    (h5 : 5 ≤ c.rx.val.length)
    (hl : (c.rx.val[3]!).val * 256 + (c.rx.val[4]!).val = c.rx.val.length - 5)
    (hmax : c.rx.val.length - 5 ≤ 2 ^ 14 + 256) :
    tls12.connection.Connection12.open inst c ⦃ y =>
      y.2 = { c with read := y.2.read, rx := y.2.rx } ∧ y.2.rx.val.length = c.rx.val.length ∧
      (∃ keys', KeysRep inst.providerProviderInst.RecordKeyInst y.2.read keys') ∧
      match y.1 with
      | .Ok tl => ∃ data, Tls.Spec.Tls12.openRecord12 keys (recordOf c.rx.val) =
          .ok (specCT tl.1, data) ∧
          bs ((y.2.rx.val.drop tl.2.1.val).take tl.2.2.val) = data ∧
          tl.2.1.val + tl.2.2.val ≤ c.rx.val.length ∧
          KeysRep inst.providerProviderInst.RecordKeyInst y.2.read
            (nextKeys keys (recordOf c.rx.val))
      | .Err e => ∃ a, Tls.Spec.Tls12.openRecord12 keys (recordOf c.rx.val) = .error a ∧
          errAlert e = some a ⦄ := by
  have hd : (alloc.vec.Vec.deref c.rx).val = c.rx.val := TlsClient.SessionP.deref_val _
  have hfs : (recordOf c.rx.val).fragment.size = c.rx.val.length - 5 := by simp [recordOf]
  unfold tls12.connection.Connection12.open
  rw [hdit, bind_ok]
  simp only [massert, if_true, bind_ok]
  step with header_read_spec (alloc.vec.Vec.deref c.rx) (by rw [Slice.length, hd]; exact h5) as
    ⟨h, ht, hv, hlen⟩
  rw [hd] at ht hv hlen
  have htv : (recordOf c.rx.val).type = h.content_type.val := by rw [ht]; rfl
  step with code_spec record.ContentType.ChangeCipherSpec as ⟨i, hi⟩
  have hi : i.val = 20 := hi
  -- The record read in the clear.
  have plain : nextKeys keys (recordOf c.rx.val) = keys →
      (do
        let o ← record.ContentType.from_code h.content_type
        match o with
        | none =>
          let e ← tls12.connection.unexpected_record
          ok (core.result.Result.Err e, c)
        | some t =>
          let i1 ← lift (core.convert.num.FromUsizeU16.from h.len)
          ok (core.result.Result.Ok (t, record.HEADER_LEN, i1), c)) ⦃ y =>
      y.2 = { c with read := y.2.read, rx := y.2.rx } ∧ y.2.rx.val.length = c.rx.val.length ∧
      (∃ keys', KeysRep inst.providerProviderInst.RecordKeyInst y.2.read keys') ∧
      match y.1 with
      | .Ok tl => ∃ data, Tls.Spec.Tls12.plainRecord12 (recordOf c.rx.val) =
          .ok (specCT tl.1, data) ∧
          bs ((y.2.rx.val.drop tl.2.1.val).take tl.2.2.val) = data ∧
          tl.2.1.val + tl.2.2.val ≤ c.rx.val.length ∧
          KeysRep inst.providerProviderInst.RecordKeyInst y.2.read
            (nextKeys keys (recordOf c.rx.val))
      | .Err e => ∃ a, Tls.Spec.Tls12.plainRecord12 (recordOf c.rx.val) = .error a ∧
          errAlert e = some a ⦄ := by
    intro hnk
    rw [plain_eq, htv]
    step with from_code_spec h.content_type as ⟨o, ho⟩
    rw [← ho]
    cases o with
    | none =>
      simp only [tls12.connection.unexpected_record, bind_ok, WP.spec_ok, Option.map_none]
      exact ⟨trivial, trivial, ⟨keys, hk⟩, _, rfl, rfl⟩
    | some t =>
      simp only [lift, bind_ok, WP.spec_ok, Option.map_some]
      have hlv : (core.convert.num.FromUsizeU16.from h.len).val = c.rx.val.length - 5 := by
        simp only [← hl, ← hlen]; simp
      refine ⟨trivial, trivial, ⟨keys, hk⟩, _, rfl, ?_, ?_, by rw [hnk]; exact hk⟩
      · rw [show record.HEADER_LEN.val = 5 by simp [record.HEADER_LEN], hlv,
          List.take_of_length_le (by rw [List.length_drop])]
        rfl
      · rw [show record.HEADER_LEN.val = 5 by simp [record.HEADER_LEN], hlv]; omega
  cases hr : c.read with
  | none =>
    rw [hr] at hk
    cases keys with
    | some _ => exact hk.elim
    | none =>
      simp only
      exact plain rfl
  | some r =>
    rw [hr] at hk
    cases keys with
    | none => exact hk.elim
    | some kk =>
    obtain ⟨a, key, iv, seq⟩ := kk
    obtain ⟨base, hp⟩ := hk
    simp only [Tls.Spec.Tls12.openRecord12]
    by_cases hc : h.content_type = i
    · have h20 : (recordOf c.rx.val).type = Tls.Spec.ContentType.changeCipherSpec.code := by
        rw [htv, hc, hi]; rfl
      rw [if_pos hc]
      simp only [h20, ite_true]
      exact plain (by simp [nextKeys, h20])
    · have h20 : ¬ (recordOf c.rx.val).type = Tls.Spec.ContentType.changeCipherSpec.code := by
        rw [htv]; intro hc'; apply hc; apply UScalar.val_eq_imp; rw [hc', hi]; rfl
      rw [if_neg hc]
      simp only [h20, ite_false]
      simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
      have hsv : c.rx.slice.val = c.rx.val := rfl
      step with open_spec12 hp c.rx.slice (by simp only [Slice.length, hsv]; exact h5)
        (by simp only [Slice.length, hsv]; exact hl) (by simp only [Slice.length, hsv]; exact hmax) as
        ⟨res, p', s1, seq', hp', hs', q2, q3⟩
      rw [hsv] at q3
      have hlr : s1.val.length = c.rx.val.length := q2
      refine ⟨hlr, ⟨some (a, key, iv, seq'), base, hp'⟩, ?_⟩
      cases hdp : Tls.Spec.Tls12.deprotectRecord12 a key iv seq (recordOf c.rx.val) with
      | error al =>
        rw [hdp] at q3
        cases res with
        | Ok t => exact q3.elim
        | Err e => exact ⟨al, rfl, q3⟩
      | ok tc =>
        obtain ⟨t', data⟩ := tc
        rw [hdp] at q3
        cases res with
        | Err e => exact q3.elim
        | Ok tl =>
          obtain ⟨t1, t2, t3, t4, t5⟩ := q3
          rw [hs' _ rfl] at hp'
          refine ⟨data, by rw [t1], t3, by simp only [Slice.length, hsv] at t5; omega, ?_⟩
          simp only [nextKeys, if_neg h20]
          exact ⟨base, hp'⟩

/-! ## ChangeCipherSpec -/

/-- The client is where section 7.4 puts the server's ChangeCipherSpec. -/
def waitingCcs (c : tls12.connection.Connection12 P H K E D) : Bool :=
  match c.phase with
  | .Live (.WaitChangeCipherSpec _) => true
  | _ => false

theorem u8_one_data : (Tls.Spec.u8 1).data = #[1] := by
  simp [Tls.Spec.u8, Tls.Spec.uintBytes]
  exact ⟨0, by first | rfl | decide⟩

theorem bytes_one (x : Std.U8) :
    Tls.Spec.bytesEq (bs [x]) (Tls.Spec.u8 1) = decide (x.val = 1) := by
  have h0 : (bs [x]).data = #[w8 x] := rfl
  have h1 : (Tls.Spec.u8 1).data = #[1] := u8_one_data
  rw [Tls.Spec.bytesEq, h0, h1]
  by_cases hx : x.val = 1
  · have : w8 x = 1 := by apply UInt8.toNat_inj.mp; simp [hx]
    simp [this, hx]
  · have : w8 x ≠ 1 := by
      intro h; apply hx; have := congrArg UInt8.toNat h; simpa using this
    simp [this, hx]

theorem bytes_one_len (l : List Std.U8) (h : Tls.Spec.bytesEq (bs l) (Tls.Spec.u8 1) = true) :
    l.length = 1 := by
  have h2 : (bs l).data = (Tls.Spec.u8 1).data := beq_iff_eq.mp h
  rw [u8_one_data] at h2
  have := congrArg Array.size h2
  simpa [bs] using this

theorem ne_some_one (x : Std.U8) : core.cmp.PartialEq.ne.trait_default
    (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU8) (some x) (some 1#u8) =
    ok (!decide (x = 1#u8)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq]

/-- The connection once the server's ChangeCipherSpec is accepted: the pending read state is
current and the client waits for Finished. -/
def afterCcs (c : tls12.connection.Connection12 P H K E D)
    (s : tls12.handshake.WaitFinished P H K E D) (rx : alloc.vec.Vec Std.U8) :
    tls12.connection.Connection12 P H K E D :=
  { c with phase := .Live (.WaitFinished s), read := c.pending_read, pending_read := none, rx := rx }

/-- `change_cipher_spec`: `onChangeCipherSpec` of the record's fragment, at `start` in `rx`. On
success the pending read state becomes current and the client waits for the server's Finished. -/
theorem change_cipher_spec_spec12 {inst : prf.PrfProvider P H K E D}
    (c : tls12.connection.Connection12 P H K E D) (start len : Std.Usize)
    (hr : start.val + len.val ≤ c.rx.val.length)
    (hpend : waitingCcs c = true → c.pending_read.isSome = true) :
    tls12.connection.Connection12.change_cipher_spec inst c start len ⦃ y => match y.1 with
      | .Ok () => ∃ s, c.phase = .Live (.WaitChangeCipherSpec s) ∧
          y.2 = afterCcs c s y.2.rx ∧ y.2.rx.val = [] ∧
          Tls.Spec.Tls12.onChangeCipherSpec true (!c.hs.val.isEmpty)
            (bs ((c.rx.val.drop start.val).take len.val)) = .ok ()
      | .Err e => y.2 = c ∧ errAlert e = some .unexpectedMessage ∧
          Tls.Spec.Tls12.onChangeCipherSpec (waitingCcs c) (!c.hs.val.isEmpty)
            (bs ((c.rx.val.drop start.val).take len.val)) = .error .unexpectedMessage ⦄ := by
  have hd : (alloc.vec.Vec.deref c.rx).val = c.rx.val := TlsClient.SessionP.deref_val _
  have refuse : ∀ (w p : Bool) (f : ByteArray),
      ¬ (w = true ∧ ¬ p = true ∧ Tls.Spec.bytesEq f (Tls.Spec.u8 1) = true) →
      Tls.Spec.Tls12.onChangeCipherSpec w p f = .error .unexpectedMessage := by
    intro w p f hn
    unfold Tls.Spec.Tls12.onChangeCipherSpec
    rw [if_neg hn]; rfl
  have errc : ∀ (w : Bool), waitingCcs c = w → ¬ (w = true ∧ c.hs.val = [] ∧
      Tls.Spec.bytesEq (bs ((c.rx.val.drop start.val).take len.val)) (Tls.Spec.u8 1) = true) →
      Tls.Spec.Tls12.onChangeCipherSpec (waitingCcs c) (!c.hs.val.isEmpty)
        (bs ((c.rx.val.drop start.val).take len.val)) = .error .unexpectedMessage := by
    intro w hw hn
    apply refuse
    rintro ⟨h1, h2, h3⟩
    apply hn
    refine ⟨by rw [← hw, h1], ?_, h3⟩
    cases hh : c.hs.val with
    | nil => rfl
    | cons _ _ => rw [hh] at h2; simp at h2
  unfold tls12.connection.Connection12.change_cipher_spec
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, core.option.OptionShared0T.copied, bind_ok, Slice.getElem?_Usize_eq,
    hd]
  rcases hph : c.phase with s1 | _ | e
  rotate_left
  · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, WP.spec_ok]
    exact ⟨by rw [← hph], rfl, errc false (by simp [waitingCcs, hph]) (by simp)⟩
  · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, WP.spec_ok]
    exact ⟨by rw [← hph], rfl, errc false (by simp [waitingCcs, hph]) (by simp)⟩
  cases s1
  case WaitChangeCipherSpec s2 =>
    have hw : waitingCcs c = true := by simp [waitingCcs, hph]
    simp only [bind_ok, uncurry_apply_pair, if_true]
    have hrefuse : ¬ (len.val = 1 ∧ c.rx.val[start.val]? = some 1#u8 ∧ c.hs.val = []) →
        Tls.Spec.Tls12.onChangeCipherSpec (waitingCcs c) (!c.hs.val.isEmpty)
          (bs ((c.rx.val.drop start.val).take len.val)) = .error .unexpectedMessage := by
      intro hn
      apply errc true hw
      rintro ⟨-, h2, h3⟩
      apply hn
      have hl1 := bytes_one_len _ h3
      simp only [List.length_take, List.length_drop] at hl1
      have hlen : len.val = 1 := by omega
      refine ⟨hlen, ?_, h2⟩
      have hst : start.val < c.rx.val.length := by omega
      have e1 : (c.rx.val.drop start.val).take len.val = [c.rx.val[start.val]] := by
        rw [hlen, List.drop_eq_getElem_cons hst, List.take_succ_cons, List.take_zero]
      rw [e1, bytes_one] at h3
      rw [List.getElem?_eq_getElem hst]
      congr 1
      apply UScalar.val_eq_imp
      simpa using h3
    by_cases hl1 : len = 1#usize
    swap
    · rw [if_pos (by simpa using hl1)]
      simp only [WP.spec_ok]
      refine ⟨by rw [← hph], rfl, hrefuse (fun h => hl1 (UScalar.val_eq_imp _ _ (by simp [h.1])))⟩
    rw [if_neg (by simp [hl1])]
    have hlv : len.val = 1 := by rw [hl1]; rfl
    have hst : start.val < c.rx.val.length := by omega
    rw [List.getElem?_eq_getElem hst]
    rw [ne_some_one, bind_ok]
    have e1 : (c.rx.val.drop start.val).take len.val = [c.rx.val[start.val]] := by
      rw [hlv, List.drop_eq_getElem_cons hst, List.take_succ_cons, List.take_zero]
    by_cases hx : c.rx.val[start.val] = 1#u8
    swap
    · simp only [hx, decide_false, Bool.not_false, ite_true, WP.spec_ok]
      refine ⟨by rw [← hph], rfl, hrefuse (fun h => hx ?_)⟩
      have := h.2.1
      rw [List.getElem?_eq_getElem hst] at this
      exact Option.some.inj this
    simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    step with TlsClient.SessionP.vec_empty c.hs as ⟨b1, hb1⟩
    by_cases hh : c.hs.val = []
    swap
    · have hh' : b1 = false := by
        cases b1 with
        | false => rfl
        | true => exact absurd (hb1.mp rfl) hh
      simp only [hh', Bool.false_eq_true, ite_false, WP.spec_ok]
      refine ⟨by rw [← hph], rfl, hrefuse (fun h => hh h.2.2)⟩
    have hh' : b1 = true := hb1.mpr hh
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp (hpend hw)
    simp only [hh', ite_true, alloc.vec.Vec.clear, core.option.Option.take, hpr, bind_ok]
    simp only [core.option.Option.is_some, Option.isSome_some, massert, ite_true, bind_ok,
      core.mem.replace, tls12.handshake.change_cipher_spec, WP.spec_ok]
    refine ⟨s2, rfl, ?_, rfl, ?_⟩
    · simp only [afterCcs, hpr]
    · unfold Tls.Spec.Tls12.onChangeCipherSpec
      rw [e1, bytes_one, hx, if_pos]
      · rfl
      · refine ⟨rfl, ?_, by simp⟩
        simp [hh]
  all_goals
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, WP.spec_ok]
    exact ⟨by rw [← hph], rfl, errc false (by simp [waitingCcs, hph]) (by simp)⟩

end TlsClient.Ccs12P
