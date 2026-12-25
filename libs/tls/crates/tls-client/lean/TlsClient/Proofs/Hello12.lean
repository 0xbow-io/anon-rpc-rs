import TlsClient.Proofs.Offered
import TlsClient.Proofs.Prf
import TlsClient.Proofs.Steps
import Tls.Spec.Hello12

/-!
# The TLS 1.2 ServerHello (RFC 5246 sections 7.4.1.3 and 7.4.1.4)

`tls12::messages::decode_server_hello` against `Tls.Spec.Tls12.decodeServerHelloBody`, for every
input: the same bodies accepted with the same fields, and every refusal with the specification's
alert. The client's array of 32 seen extension types never fills: every type it keeps is one of
six, and a repeat is refused first.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Hello12P

open TlsClient.RecordP (errAlert Agrees)
open TlsClient.CodecP
open TlsClient.MessageP (start start_wf new_eq)
open Tls.Spec (Decoder DecodeError Cursor)
open Tls.Spec.Tls12 (Reader)

/-- A reader call against the alert-raising reader `d`, run from reader `r`. -/
def ReadsA {α β : Type} (rel : α → β → Prop) (d : Reader β) (r : codec.Reader) :
    core.result.Result α error.Error × codec.Reader → Prop
  | (.Ok a, r') => ∃ b, StateT.run d (cur r) = .ok (b, cur r') ∧ rel a b ∧ r'.input = r.input ∧ Wf r'
  | (.Err e, _) => ∃ al, StateT.run d (cur r) = .error al ∧ errAlert e = some al

theorem lift_run {β : Type} (d : Decoder β) (c : Cursor) :
    StateT.run (Reader.lift d) c =
      match StateT.run d c with
      | .ok r => .ok r
      | .error e => .error e.alert := rfl

theorem reads_lift {α β : Type} {rel : α → β → Prop} {d : Decoder β} {r : codec.Reader}
    {p : core.result.Result α error.Error × codec.Reader} (h : Reads rel d r p) :
    ReadsA rel (Reader.lift d) r p := by
  obtain ⟨res, r'⟩ := p
  cases res with
  | Ok a =>
    obtain ⟨b, hrun, hrel, hin, hw⟩ := h
    exact ⟨b, by rw [lift_run, hrun], hrel, hin, hw⟩
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    exact ⟨de.alert, by rw [lift_run, hrun], he⟩

theorem spec_reads_lift {α β : Type} {rel : α → β → Prop} {d : Decoder β} {r : codec.Reader}
    {m : Result (core.result.Result α error.Error × codec.Reader)}
    (h : m ⦃ p => Reads rel d r p ⦄) : m ⦃ p => ReadsA rel (Reader.lift d) r p ⦄ :=
  WP.spec_mono h (fun _ hp => reads_lift hp)

/-! ## One extension -/

/-- The extensions the Rust reader kept, as the specification's. -/
def ExtRel (x : tls12.messages.ServerHelloExtensions) (e : Tls.Spec.Tls12.ServerHelloExtensions) :
    Prop :=
  x.extended_master_secret = e.extendedMasterSecret ∧ x.status_request = e.statusRequest ∧
    x.server_name = e.serverName ∧ x.alpn.map (fun s => bs s.val) = e.alpn ∧
    x.renegotiation_info.map (fun s => bs s.val) = e.renegotiationInfo ∧
    x.ec_point_formats.map (fun s => bs s.val) = e.ecPointFormats

theorem empty_spec (data : Slice Std.U8) :
    tls12.messages.empty data ⦃ r =>
      (r = .Ok () ∧ data.length = 0) ∨
        (∃ e, r = .Err e ∧ errAlert e = some .decodeError ∧ data.length ≠ 0) ⦄ := by
  unfold tls12.messages.empty
  step as ⟨b, hb⟩
  have hb' : b = true ↔ data.val = [] := by simpa using hb
  cases b with
  | true =>
    simp only [ite_true, WP.spec_ok]
    simp [Slice.length, hb'.mp rfl]
  | false =>
    simp only [Bool.false_eq_true, ite_false, error.Error.decode, bind_ok, WP.spec_ok]
    refine Or.inr ⟨_, rfl, rfl, fun h0 => ?_⟩
    have : data.val = [] := List.eq_nil_of_length_eq_zero h0
    exact absurd (hb'.mpr this) (by simp)

set_option linter.unusedSimpArgs false in
/-- `record_extension`: `Tls.Spec.Tls12.recordExtension`. -/
theorem record_extension_spec (x : tls12.messages.ServerHelloExtensions)
    (e : Tls.Spec.Tls12.ServerHelloExtensions) (h : ExtRel x e) (t : Std.U16) (data : Slice Std.U8) :
    tls12.messages.record_extension x t data ⦃ res =>
      Agrees (fun _ e' => ExtRel res.2 e') res.1
        (Tls.Spec.Tls12.recordExtension e t.val (bs data.val)) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold tls12.messages.record_extension Tls.Spec.Tls12.recordExtension
  have hne : ∀ (a b : Nat), a ≠ b → ¬ (a = b) := fun _ _ h => h
  split
  case h_1 | h_2 | h_3 =>
    apply WP.spec_bind (empty_spec data)
    rintro r (⟨rfl, hl⟩ | ⟨err, rfl, he, hl⟩)
    · question
      simp [Tls.Spec.Tls12.extExtendedMasterSecret, Tls.Spec.Tls12.extStatusRequest,
        Tls.Spec.Tls12.extServerName, Slice.length] at hl ⊢
      simp +decide [hl, Agrees, ExtRel, h1, h2, h3, h4, h5, h6, pure, Except.pure]
    · question
      simp [Tls.Spec.Tls12.extExtendedMasterSecret, Tls.Spec.Tls12.extStatusRequest,
        Tls.Spec.Tls12.extServerName, Slice.length] at hl ⊢
      simp +decide [hl, he, Agrees, throw, throwThe, MonadExceptOf.throw]
  case h_4 | h_5 | h_6 =>
    simp +decide [Tls.Spec.Tls12.extExtendedMasterSecret, Tls.Spec.Tls12.extStatusRequest,
      Tls.Spec.Tls12.extServerName, Tls.Spec.Tls12.extAlpn, Tls.Spec.Tls12.extRenegotiationInfo,
      Tls.Spec.Tls12.extEcPointFormats, Agrees, ExtRel, h1, h2, h3, h4, h5, h6, pure, Except.pure]
  case h_7 n0 n1 n2 n3 n4 n5 =>
    have m0 : t.val ≠ 23 := MessageP.ne16 n0
    have m1 : t.val ≠ 5 := MessageP.ne16 n1
    have m2 : t.val ≠ 0 := MessageP.ne16 n2
    have m3 : t.val ≠ 16 := MessageP.ne16 n3
    have m4 : t.val ≠ 65281 := MessageP.ne16 n4
    have m5 : t.val ≠ 11 := MessageP.ne16 n5
    simp [Tls.Spec.Tls12.extExtendedMasterSecret, Tls.Spec.Tls12.extStatusRequest,
      Tls.Spec.Tls12.extServerName, Tls.Spec.Tls12.extAlpn, Tls.Spec.Tls12.extRenegotiationInfo,
      Tls.Spec.Tls12.extEcPointFormats, tls12.messages.unsupported, Agrees, m0, m1, m2, m3, m4, m5,
      throw, throwThe, MonadExceptOf.throw]
    rfl


/-! ## The extension block -/

open Tls.Spec.Tls12 (extensionsAux recordExtension)

theorem rem_run (c : Cursor) :
    StateT.run (Reader.lift Decoder.remaining) c = .ok (c.buf.size - c.pos, c) := rfl

theorem fail_run {α : Type} (a : Tls.Spec.AlertDescription) (c : Cursor) :
    StateT.run (Reader.fail a : Reader α) c = .error a := rfl

theorem aux_done (fuel : Nat) (e : Tls.Spec.Tls12.ServerHelloExtensions) (s : List Nat) (c : Cursor)
    (h : c.buf.size - c.pos = 0) : StateT.run (extensionsAux fuel e s) c = .ok (e, c) := by
  cases fuel <;> simp [extensionsAux, StateT.run_bind, rem_run, h] <;> rfl

theorem ex_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem aux_next (fuel : Nat) (e : Tls.Spec.Tls12.ServerHelloExtensions) (s : List Nat) (c : Cursor)
    (h : c.buf.size - c.pos ≠ 0) :
    StateT.run (extensionsAux (fuel + 1) e s) c =
      match StateT.run (Reader.lift Decoder.u16) c with
      | .error a => .error a
      | .ok (t, c1) =>
        match StateT.run (Reader.lift (Decoder.vector 0 (2 ^ 16 - 1))) c1 with
        | .error a => .error a
        | .ok (data, c2) =>
          if s.contains t then .error .illegalParameter
          else match recordExtension e t data with
            | .ok e' => StateT.run (extensionsAux fuel e' (s ++ [t])) c2
            | .error a => .error a := by
  simp only [extensionsAux, StateT.run_bind, rem_run]
  show StateT.run (if c.buf.size - c.pos = 0 then pure e else _) c = _
  rw [ite_of_neg h, StateT.run_bind]
  rcases hu : StateT.run (Reader.lift Decoder.u16) c with a | ⟨t, c1⟩
  · rfl
  · rw [ex_ok_bind]
    dsimp only
    rw [StateT.run_bind]
    rcases hv : StateT.run (Reader.lift (Decoder.vector 0 (2 ^ 16 - 1))) c1 with a | ⟨data, c2⟩
    · rfl
    · rw [ex_ok_bind]
      dsimp only
      split
      · rfl
      · split <;> rename_i hr <;> rw [hr]
        rfl


/-- The six extension types the reader keeps. -/
def known : List Nat := [23, 5, 0, 16, 65281, 11]

theorem record_known {e e' : Tls.Spec.Tls12.ServerHelloExtensions} {t : Nat} {data : ByteArray}
    (h : recordExtension e t data = .ok e') : t ∈ known := by
  unfold recordExtension at h
  simp only [Tls.Spec.Tls12.extExtendedMasterSecret, Tls.Spec.Tls12.extStatusRequest,
    Tls.Spec.Tls12.extServerName, Tls.Spec.Tls12.extAlpn, Tls.Spec.Tls12.extRenegotiationInfo,
    Tls.Spec.Tls12.extEcPointFormats] at h
  by_cases hk : t ∈ known
  · exact hk
  · simp only [known, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hk
    simp [n1, n2, n3, n4, n5, n6, throw, throwThe, MonadExceptOf.throw] at h

theorem seen_le {l : List Nat} (hn : l.Nodup) (hk : ∀ x ∈ l, x ∈ known) : l.length ≤ 6 :=
  (List.Nodup.subperm hn hk).length_le

theorem take_set_succ {T : Type} (l : List T) (n : Nat) (v : T) (h : n < l.length) :
    (l.set n v).take (n + 1) = l.take n ++ [v] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl n), List.getElem?_set_self h]
  rfl

/-- What the extension loop returns, against the specification's run `T` over block `blk`. -/
def AuxOut (blk : Slice Std.U8) (T : Except Tls.Spec.AlertDescription
      (Tls.Spec.Tls12.ServerHelloExtensions × Cursor)) :
    core.result.Result tls12.messages.ServerHelloExtensions error.Error → Prop
  | .Ok x => ∃ e c, T = .ok (e, c) ∧ ExtRel x e ∧ c.buf = bs blk.val ∧ c.pos = c.buf.size
  | .Err err => ∃ a, T = .error a ∧ errAlert err = some a

/-- The loop's state against the specification's: the same result `T` from here on. -/
def LoopInv (blk : Slice Std.U8) (T : Except Tls.Spec.AlertDescription
      (Tls.Spec.Tls12.ServerHelloExtensions × Cursor))
    (x : codec.Reader × tls12.messages.ServerHelloExtensions × Array Std.U16 32#usize × Std.Usize) :
    Prop :=
  ∃ fuel e, Wf x.1 ∧ x.1.input = blk ∧ ExtRel x.2.1 e ∧ x.2.2.2.val ≤ 6 ∧
    ((x.2.2.1.val.take x.2.2.2.val).map (·.val)).Nodup ∧
    (∀ t ∈ (x.2.2.1.val.take x.2.2.2.val).map (·.val), t ∈ known) ∧
    x.1.input.length - x.1.pos.val ≤ fuel ∧
    StateT.run (extensionsAux fuel e ((x.2.2.1.val.take x.2.2.2.val).map (·.val))) (cur x.1) = T

theorem loop_spec (blk : Slice Std.U8) (T : Except Tls.Spec.AlertDescription
      (Tls.Spec.Tls12.ServerHelloExtensions × Cursor))
    (x : codec.Reader × tls12.messages.ServerHelloExtensions × Array Std.U16 32#usize × Std.Usize)
    (hx : LoopInv blk T x) :
    tls12.messages.decode_extensions_loop x.1 x.2.1 x.2.2.1 x.2.2.2 ⦃ res => AuxOut blk T res ⦄ := by
  unfold tls12.messages.decode_extensions_loop
  apply loop.spec_decr_nat
    (fun (y : codec.Reader × tls12.messages.ServerHelloExtensions × Array Std.U16 32#usize ×
      Std.Usize) => y.1.input.length - y.1.pos.val) (LoopInv blk T)
  · rintro ⟨r, out, seen, n⟩ ⟨fuel, e, hw, hin, hrel, hn6, hnd, hkn, hfuel, hT⟩
    simp only at hw hin hrel hn6 hnd hkn hfuel hT ⊢
    unfold tls12.messages.decode_extensions_loop.body
    simp only [codec.Reader.is_empty, bind_ok]
    by_cases hb : r.pos = Slice.len r.input
    · simp only [hb, decide_true, ite_true, WP.spec_ok]
      have hp : r.pos.val = r.input.length := by rw [hb]; simp
      have h0 : (cur r).buf.size - (cur r).pos = 0 := by
        simp only [cur, bs_size]; rw [hp]; simp [Slice.length]
      rw [aux_done _ _ _ _ h0] at hT
      exact ⟨e, cur r, hT.symm, hrel, by simp [cur, hin], by simp only [cur, bs_size]; rw [hp]⟩
    · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
      have hp : r.pos.val ≠ r.input.length := fun h => hb (UScalar.val_eq_imp _ _ (by simpa using h))
      have hwl : r.pos.val ≤ r.input.length := hw
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hne : (cur r).buf.size - (cur r).pos ≠ 0 := by
        simp only [cur, bs_size]; simp only [Slice.length] at hwl hp; omega
      rw [aux_next _ _ _ _ hne] at hT
      apply WP.spec_bind (u16_spec r hw)
      rintro ⟨r1, r2⟩ h1
      cases r1 with
      | Err err =>
        obtain ⟨de, hrun, he⟩ := h1
        simp only [lift_run, hrun] at hT
        question
        exact ⟨de.alert, hT.symm, he⟩
      | Ok val =>
        obtain ⟨t, hrun, htv, hin2, hw2⟩ := h1
        have hpos2 := MessageP.uint_pos (w := 2) hrun
        simp only [lift_run, hrun] at hT
        question
        have hw2' : r2.pos.val ≤ r2.input.length := hw2
        apply WP.spec_bind (MessageP.vector_reads r2 2#usize 0#usize 65535#usize 0 (2 ^ 16 - 1) hw2 rfl rfl
          (by decide))
        rintro ⟨r3, r4⟩ h3
        cases r3 with
        | Err err =>
          obtain ⟨de, hrun3, he⟩ := h3
          simp only [hrun3] at hT
          question
          exact ⟨de.alert, hT.symm, he⟩
        | Ok val1 =>
          obtain ⟨data, hrun3, hdata, hin4, hw4⟩ := h3
          have hpos4 := MessageP.vector_pos hrun3
          simp only [hrun3] at hT
          question
          have hsl : seen.val.length = 32 := by simp
          have hnl : n.val ≤ (Array.to_slice seen).length := by
            simp [Array.to_slice, Slice.length]; omega
          simp only [lift, bind_ok]
          step with PrfP.get_range_to_spec (Array.to_slice seen) n hnl as ⟨o, ear, ho, hear, hearl⟩
          subst ho
          simp only [core.option.Option.unwrap_or_default, bind_ok, ChecksP.contains16]
          have hc : ChecksP.nats ear = (seen.val.take n.val).map (·.val) := by
            simp [ChecksP.nats, hear, Array.to_slice]
          rw [hc, htv]
          by_cases hdup : ((seen.val.take n.val).map (·.val)).contains t = true
          · simp only [hdup, ite_true] at hT ⊢
            simp only [error.Error.illegal, bind_ok, WP.spec_ok]
            exact ⟨_, hT.symm, rfl⟩
          · simp only [hdup, Bool.false_eq_true, ite_false] at hT ⊢
            have hn32 : n.val < (Array.to_slice seen).length := by
              simp [Array.to_slice, Slice.length]; omega
            simp only [Array.to_slice_mut]
            step with PrfP.get_mut_usize_spec (Array.to_slice seen) n hn32 as ⟨o1, back, ho1, hback⟩
            subst ho1
            simp only
            step as ⟨n1, hn1⟩
            apply WP.spec_bind (record_extension_spec out e hrel val val1)
            rintro ⟨r5, out1⟩ h5
            simp only at h5
            cases r5 with
            | Err err =>
              question
              rw [hdata] at h5
              revert h5 hT
              rw [htv]
              cases hre : recordExtension e t data with
              | ok e' => intro _ h5; simp [Agrees] at h5
              | error a =>
                intro hT h5
                exact ⟨a, hT.symm, h5⟩
            | Ok u =>
              question
              rw [hdata, htv] at h5
              cases hre : recordExtension e t data with
              | error a => rw [hre] at h5; simp [Agrees] at h5
              | ok e' =>
                rw [hre] at h5 hT
                simp only [Agrees] at h5
                have hset : (Array.from_slice seen (back (some val))).val = seen.val.set n.val val := by
                  rw [Array.from_slice_val _ _ (by rw [hback]; simp)]
                  rw [hback]; simp [Array.to_slice]
                have htk : ((Array.from_slice seen (back (some val))).val.take n1.val).map (·.val) =
                    (seen.val.take n.val).map (·.val) ++ [t] := by
                  rw [hset, hn1, take_set_succ _ _ _ (by omega)]
                  simp [htv]
                have hnd' : ((seen.val.take n.val).map (·.val) ++ [t]).Nodup := by
                  rw [List.nodup_append]
                  refine ⟨hnd, List.nodup_singleton t, ?_⟩
                  intro a ha b hb' hab
                  simp only [List.mem_singleton] at hb'
                  subst hb'; subst hab
                  exact hdup (by simpa using ha)
                have hkn' : ∀ x ∈ (seen.val.take n.val).map (·.val) ++ [t], x ∈ known := by
                  intro x hx
                  rcases List.mem_append.mp hx with hx | hx
                  · exact hkn x hx
                  · rw [List.mem_singleton.mp hx]; exact record_known hre
                have hlen := seen_le hnd' hkn'
                have htl : ((seen.val.take n.val).map (·.val)).length = n.val := by simp; omega
                obtain ⟨hb4, hp4, hle4, _, _, _⟩ := hpos4
                obtain ⟨hb2, hp2, _⟩ := hpos2
                have hlw : Tls.Spec.lengthWidth (2 ^ 16 - 1) = 2 := by decide
                simp only [cur, bs_size, hlw] at hb4 hp4 hle4 hb2 hp2
                have hl4 : r4.input.length = r.input.length := by rw [hin4, hin2]
                simp only [Slice.length] at hl4 hfuel hp ⊢
                refine ⟨⟨f, e', hw4, by rw [hin4, hin2, hin], h5, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
                · simp only; rw [hn1]; simp only [List.length_append, htl] at hlen; omega
                · simp only; rw [htk]; exact hnd'
                · simp only; rw [htk]; exact hkn'
                · simp only [Slice.length]; omega
                · simp only; rw [htk]; exact hT
                · rw [hin2] at hle4; omega
  · exact hx


theorem run_eq {α : Type} (d : Reader α) (b : ByteArray) :
    Reader.run d b =
      match StateT.run d ⟨b, 0⟩ with
      | .ok (a, c) => if c.pos = b.size then .ok a else .error Tls.Spec.AlertDescription.decodeError
      | .error e => .error e := by
  simp only [Reader.run]
  rcases StateT.run d ⟨b, 0⟩ with e | ⟨a, c⟩
  · rfl
  · show (if c.pos = b.size then pure a else throw Tls.Spec.AlertDescription.decodeError) =
      (if c.pos = b.size then Except.ok a else Except.error Tls.Spec.AlertDescription.decodeError)
    split <;> rfl

theorem rl_ok {β γ : Type} {d : Decoder β} {k : β → Reader γ} {c c' : Cursor} {v : β}
    (h : StateT.run d c = .ok (v, c')) :
    StateT.run (Reader.lift d >>= k) c = StateT.run (k v) c' := by
  rw [StateT.run_bind, lift_run, h]; rfl

theorem rl_err {β γ : Type} {d : Decoder β} {k : β → Reader γ} {c : Cursor} {e : DecodeError}
    (h : StateT.run d c = .error e) :
    StateT.run (Reader.lift d >>= k) c = .error e.alert := by
  rw [StateT.run_bind, lift_run, h]; rfl

theorem within_bind {α γ : Type} (b : ByteArray) (d : Reader α) (k : α → Reader γ) (c : Cursor) :
    StateT.run (Reader.within b d >>= k) c =
      match Reader.run d b with
      | .ok a => StateT.run (k a) c
      | .error e => .error e := by
  rw [StateT.run_bind]
  unfold Reader.within
  simp only [StateT.run]
  cases Reader.run d b <;> rfl

theorem pure_bind_run {α γ : Type} (a : α) (k : α → Reader γ) (c : Cursor) :
    StateT.run (pure a >>= k) c = StateT.run (k a) c := rfl

theorem ex_pure {ε α : Type} (a : α) : (pure a : Except ε α) = Except.ok a := rfl

theorem rem_dec (c : Cursor) :
    StateT.run Decoder.remaining c = .ok (c.buf.size - c.pos, c) := rfl

/-- No extension, as the client's default. -/
def ext0 : tls12.messages.ServerHelloExtensions := ⟨false, false, false, none, none, none⟩

theorem ext_default :
    tls12.messages.ServerHelloExtensions.Insts.CoreDefaultDefault.default = ok ext0 := by
  simp [tls12.messages.ServerHelloExtensions.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default, core.option.Option.Insts.CoreDefaultDefault.default, ext0]

theorem ext_none : ExtRel ext0 Tls.Spec.Tls12.ServerHelloExtensions.none := by
  simp [ExtRel, ext0, Tls.Spec.Tls12.ServerHelloExtensions.none]

/-- `decode_extensions`: the block of section 7.4.1.4, read whole. -/
theorem decode_extensions_spec (blk : Slice Std.U8) :
    tls12.messages.decode_extensions blk ⦃ res =>
      Agrees ExtRel res (Reader.run (extensionsAux (bs blk.val).size
        Tls.Spec.Tls12.ServerHelloExtensions.none []) (bs blk.val)) ⦄ := by
  unfold tls12.messages.decode_extensions
  rw [new_eq, ext_default]
  simp only [bind_ok]
  apply WP.spec_mono (loop_spec blk (StateT.run (extensionsAux (bs blk.val).size
    Tls.Spec.Tls12.ServerHelloExtensions.none []) ⟨bs blk.val, 0⟩)
    (start blk, _, Array.repeat 32#usize 0#u16, 0#usize) ?_)
  · intro res h
    rw [run_eq]
    cases res with
    | Ok x =>
      obtain ⟨e, c, hT, hrel, hb, hp⟩ := h
      rw [hT]
      simp only
      rw [hb] at hp
      rw [ite_of_pos hp]
      exact hrel
    | Err err =>
      obtain ⟨a, hT, he⟩ := h
      rw [hT]
      exact he
  · refine ⟨(bs blk.val).size, _, start_wf blk, rfl, ext_none, by simp, by simp, by simp, ?_, rfl⟩
    simp [start, bs_size, Slice.length]


/-! ## The ServerHello body -/

/-- A decoded ServerHello, as the specification's. -/
def ShRel (x : tls12.messages.ServerHello12) (sh : Tls.Spec.Tls12.ServerHello) : Prop :=
  x.legacy_version.val = sh.serverVersion ∧ bs x.random.val = sh.random ∧ x.random.length = 32 ∧
    x.cipher_suite.val = sh.cipherSuite ∧ x.compression.val = sh.compressionMethod ∧
    ExtRel x.extensions sh.extensions

/-- `decode_server_hello`: section 7.4.1.3's body, for every input. -/
theorem decode_server_hello_spec (body : Slice Std.U8) :
    tls12.messages.decode_server_hello body ⦃ res =>
      Agrees ShRel res (Reader.run Tls.Spec.Tls12.decodeServerHelloBody (bs body.val)) ⦄ := by
  rw [run_eq]
  have hc0 : (⟨bs body.val, 0⟩ : Cursor) = cur (start body) := rfl
  rw [hc0]
  unfold tls12.messages.decode_server_hello Tls.Spec.Tls12.decodeServerHelloBody
  rw [new_eq]
  simp only [bind_ok]
  apply WP.spec_bind (u16_spec _ (start_wf body))
  rintro ⟨r1, r2⟩ h1
  cases r1 with
  | Err err =>
    obtain ⟨de, hrun, he⟩ := h1
    question
    rw [rl_err hrun]
    exact he
  | Ok v =>
    obtain ⟨sv, hrun, hv, hin2, hw2⟩ := h1
    question
    rw [rl_ok hrun]
    apply WP.spec_bind (take_spec r2 32#usize hw2)
    rintro ⟨r3, r4⟩ h3
    cases r3 with
    | Err err =>
      obtain ⟨de, hrun3, he⟩ := h3
      rw [show (32#usize).val = 32 from rfl] at hrun3
      question
      rw [rl_err hrun3]
      exact he
    | Ok rnd =>
      obtain ⟨rb, hrun3, ⟨hrb, hrl⟩, hin4, hw4⟩ := h3
      rw [show (32#usize).val = 32 from rfl] at hrun3
      question
      rw [rl_ok hrun3]
      apply WP.spec_bind (MessageP.vector_reads r4 1#usize 0#usize 32#usize 0 32 hw4 rfl rfl
        (by decide))
      rintro ⟨r5, r6⟩ h5
      cases r5 with
      | Err err =>
        obtain ⟨de, hrun5, he⟩ := h5
        question
        rw [rl_err hrun5]
        exact he
      | Ok sid =>
        obtain ⟨sb, hrun5, _, hin6, hw6⟩ := h5
        question
        rw [rl_ok hrun5]
        apply WP.spec_bind (u16_spec r6 hw6)
        rintro ⟨r7, r8⟩ h7
        cases r7 with
        | Err err =>
          obtain ⟨de, hrun7, he⟩ := h7
          question
          rw [rl_err hrun7]
          exact he
        | Ok cs =>
          obtain ⟨csn, hrun7, hcs, hin8, hw8⟩ := h7
          question
          rw [rl_ok hrun7]
          apply WP.spec_bind (u8_spec r8 hw8)
          rintro ⟨r9, r10⟩ h9
          cases r9 with
          | Err err =>
            obtain ⟨de, hrun9, he⟩ := h9
            question
            rw [rl_err hrun9]
            exact he
          | Ok cm =>
            obtain ⟨cmn, hrun9, hcm, hin10, hw10⟩ := h9
            question
            rw [rl_ok hrun9, rl_ok (rem_dec _)]
            have hin : r10.input = body := by rw [hin10, hin8, hin6, hin4, hin2]; rfl
            have hbuf : ∀ r : codec.Reader, r.input = body → (cur r).buf.size = (bs body.val).size :=
              fun r h => by simp [cur, h]
            have hw10' : r10.pos.val ≤ r10.input.length := hw10
            simp only [codec.Reader.is_empty, bind_ok]
            by_cases hb : r10.pos = Slice.len r10.input
            · simp only [hb, decide_true, ite_true]
              have hp : r10.pos.val = r10.input.length := by rw [hb]; simp
              have h0 : (cur r10).buf.size - (cur r10).pos = 0 := by
                simp only [cur, bs_size]; rw [hp]; simp [Slice.length]
              rw [ite_of_pos h0, pure_bind_run, StateT.run_pure, ext_default]
              simp only [bind_ok]
              apply WP.spec_bind (finish_spec r10)
              intro r11 h11
              cases r11 with
              | Ok u =>
                question
                simp only [ex_pure]
                rw [← hbuf r10 hin, ite_of_pos h11]
                exact ⟨hv, hrb, hrl, hcs, hcm, ext_none⟩
              | Err err =>
                obtain ⟨hne, _⟩ := h11
                exfalso; apply hne
                simp only [cur, bs_size]; rw [hp]
            · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
              have hp : r10.pos.val ≠ r10.input.length :=
                fun h => hb (UScalar.val_eq_imp _ _ (by simpa using h))
              have hne : (cur r10).buf.size - (cur r10).pos ≠ 0 := by
                simp only [cur, bs_size]; simp only [Slice.length] at hw10' hp; omega
              rw [ite_of_neg hne]
              apply WP.spec_bind (MessageP.vector_reads r10 2#usize 0#usize 65535#usize 0 (2 ^ 16 - 1)
                hw10 rfl rfl (by decide))
              rintro ⟨r11, r12⟩ h11
              cases r11 with
              | Err err =>
                obtain ⟨de, hrun11, he⟩ := h11
                question
                rw [rl_err hrun11]
                exact he
              | Ok blk =>
                obtain ⟨b, hrun11, hblk, hin12, hw12⟩ := h11
                question
                rw [rl_ok hrun11, within_bind, ← hblk]
                apply WP.spec_bind (decode_extensions_spec blk)
                intro r13 h13
                cases hR : Reader.run (extensionsAux (bs blk.val).size
                    Tls.Spec.Tls12.ServerHelloExtensions.none []) (bs blk.val) with
                | error a =>
                  rw [hR] at h13
                  cases r13 with
                  | Ok _ => simp [Agrees] at h13
                  | Err err =>
                    question
                    exact h13
                | ok e' =>
                  rw [hR] at h13
                  cases r13 with
                  | Err _ => simp [Agrees] at h13
                  | Ok she =>
                    question
                    apply WP.spec_bind (finish_spec r12)
                    intro r14 h14
                    have hin' : r12.input = body := by rw [hin12, hin]
                    cases r14 with
                    | Ok u =>
                      question
                      simp only [StateT.run_pure, ex_pure]
                      rw [← hbuf r12 hin', ite_of_pos h14]
                      exact ⟨hv, hrb, hrl, hcs, hcm, h13⟩
                    | Err err =>
                      obtain ⟨hne', he⟩ := h14
                      question
                      simp only [StateT.run_pure, ex_pure]
                      rw [← hbuf r12 hin', ite_of_neg hne']
                      exact he


/-! ## The extension checks -/

theorem ex_err_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem ensure_true (a : Tls.Spec.AlertDescription) : Tls.Spec.ensure true a = .ok () := rfl

theorem ensure_false (a : Tls.Spec.AlertDescription) : Tls.Spec.ensure false a = .error a := rfl

theorem ensure_true' {c : Prop} [Decidable c] (h : c) (a : Tls.Spec.AlertDescription) :
    Tls.Spec.ensure (decide c) a = .ok () := by simp [h]; rfl

theorem ensure_false' {c : Prop} [Decidable c] (h : ¬ c) (a : Tls.Spec.AlertDescription) :
    Tls.Spec.ensure (decide c) a = .error a := by simp [h]; rfl

/-- The offered protocols, as byte strings. -/
def offeredOf (alpn : Slice (Slice Std.U8)) : List ByteArray := alpn.val.map fun a => bs a.val

/-- `chosen_protocol`: RFC 7301 section 3.1's reply; the index Rust keeps names the same protocol. -/
theorem chosen_protocol_spec (data : Slice Std.U8) (alpn : Slice (Slice Std.U8)) :
    tls12.handshake.chosen_protocol data alpn ⦃ r =>
      Agrees (fun i nm => ∃ a, alpn.val[i.val]? = some a ∧ bs a.val = nm) r
        (Tls.Spec.Tls12.chosenProtocol (offeredOf alpn) (bs data.val)) ⦄ := by
  unfold tls12.handshake.chosen_protocol Tls.Spec.Tls12.chosenProtocol
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases he : alpn.val = []
  · have : alpn.length = 0 := by simp [Slice.length, he]
    simp only [this, decide_true, ite_true, tls12.messages.unsupported, bind_ok, WP.spec_ok,
      offeredOf, he, List.map_nil, List.isEmpty_nil, Bool.not_true, ensure_false, ex_err_bind]
    rfl
  · have hl : alpn.length ≠ 0 := by simpa [Slice.length] using he
    have hne : (offeredOf alpn).isEmpty = false := by simp [offeredOf, he]
    simp only [hl, decide_false, Bool.false_eq_true, ite_false, hne, Bool.not_false, ensure_true,
      ex_ok_bind, new_eq, bind_ok]
    apply WP.spec_bind (MessageP.vector_reads (start data) 2#usize 2#usize 65535#usize 2 (2 ^ 16 - 1)
      (start_wf data) rfl rfl (by decide))
    rintro ⟨r1, r2⟩ h1
    have hc0 : (⟨bs data.val, 0⟩ : Cursor) = cur (start data) := rfl
    rw [run_eq, hc0, lift_run]
    cases r1 with
    | Err err =>
      obtain ⟨de, hrun, hE⟩ := h1
      question
      rw [hrun]
      exact hE
    | Ok val =>
      obtain ⟨lb, hrun, hlb, hin2, hw2⟩ := h1
      question
      rw [hrun]
      simp only
      apply WP.spec_bind (finish_spec r2)
      intro r3 h3
      have hsz : (cur r2).buf.size = (bs data.val).size := by simp [cur, hin2, start]
      cases r3 with
      | Err err =>
        obtain ⟨hne3, hE⟩ := h3
        question
        rw [← hsz, ite_of_neg hne3, ex_err_bind]
        exact hE
      | Ok u =>
        question
        rw [← hsz, ite_of_pos h3, ex_ok_bind]
        apply WP.spec_bind (MessageP.vector_reads (start val) 1#usize 1#usize 255#usize 1 255
          (start_wf val) rfl rfl (by decide))
        rintro ⟨r4, l1⟩ h4
        have hc1 : (⟨lb, 0⟩ : Cursor) = cur (start val) := by rw [← hlb]; rfl
        rw [hc1, lift_run]
        cases r4 with
        | Err err =>
          obtain ⟨de, hrun4, hE⟩ := h4
          question
          rw [hrun4]
          exact hE
        | Ok nm =>
          obtain ⟨nb, hrun4, hnb, hin4, hw4⟩ := h4
          question
          rw [hrun4]
          simp only [ex_ok_bind]
          simp only [codec.Reader.is_empty, bind_ok]
          have hsz4 : (cur l1).buf.size = lb.size := by rw [← hlb]; simp [cur, hin4, start]
          have hw4' : l1.pos.val ≤ l1.input.length := hw4
          by_cases hb : l1.pos = Slice.len l1.input
          · have hp : (cur l1).pos = lb.size := by
              rw [← hsz4]; simp only [cur, bs_size]; rw [hb]; simp
            simp only [hb, decide_true, ite_true]
            rw [decide_eq_true hp, ensure_true, ex_ok_bind]
            apply WP.spec_bind (SessionP.position_spec alpn nm)
            intro o ho
            cases o with
            | none =>
              have hc : (offeredOf alpn).contains nb = false := by rw [← hnb]; exact ho
              simp only [hc, ensure_false, ex_err_bind, tls12.handshake.illegal, error.Error.illegal,
                bind_ok, WP.spec_ok]
              rfl
            | some i =>
              have hc : (offeredOf alpn).contains nb = true := by
                rw [← hnb]
                simp only [offeredOf, List.contains_iff_mem, List.mem_map]
                exact ⟨nm, List.mem_of_getElem? ho, rfl⟩
              simp only [hc, ensure_true, ex_ok_bind, WP.spec_ok]
              exact ⟨nm, ho, hnb⟩
          · have hp : (cur l1).pos ≠ lb.size := by
              rw [← hsz4]; simp only [cur, bs_size]
              intro h; apply hb; apply UScalar.val_eq_imp; simpa [Slice.length] using h
            simp only [hb, decide_false, Bool.false_eq_true, ite_false, tls12.handshake.illegal,
              error.Error.illegal, bind_ok, WP.spec_ok]
            rw [decide_eq_false hp, ensure_false, ex_err_bind]
            rfl


/-- The protocol the client keeps, as the specification's. -/
def AlpnRel (alpn : Slice (Slice Std.U8)) : Option Std.Usize → Option ByteArray → Prop
  | none, none => True
  | some i, some nm => ∃ a, alpn.val[i.val]? = some a ∧ bs a.val = nm
  | _, _ => False

/-- The specification's ALPN step. -/
def alpnSpec (offered : List ByteArray) (sal : Option ByteArray) :
    Except Tls.Spec.AlertDescription (Option ByteArray) :=
  match sal with
  | some data => do pure (some (← Tls.Spec.Tls12.chosenProtocol offered data))
  | none => pure none

theorem alpn_tail_spec (al : Option (Slice Std.U8)) (alpn : Slice (Slice Std.U8))
    (K : Except Tls.Spec.AlertDescription (Option ByteArray))
    (hK : K = alpnSpec (offeredOf alpn) (al.map fun s => bs s.val)) :
    (match (generalizing := false) al with
     | none => ok (core.result.Result.Ok none)
     | some data => do
       let r ← tls12.handshake.chosen_protocol data alpn
       match r with
       | core.result.Result.Ok i => ok (core.result.Result.Ok (some i))
       | core.result.Result.Err e1 => ok (core.result.Result.Err e1)) ⦃ r =>
      Agrees (AlpnRel alpn) r K ⦄ := by
  subst hK
  cases al with
  | none => simp only [WP.spec_ok]; trivial
  | some data =>
    simp only [Option.map_some, alpnSpec]
    apply WP.spec_bind (chosen_protocol_spec data alpn)
    intro r h
    cases hc : Tls.Spec.Tls12.chosenProtocol (offeredOf alpn) (bs data.val) with
    | error a =>
      rw [hc] at h
      cases r with
      | Ok _ => simp [Agrees] at h
      | Err err => simp only [WP.spec_ok]; exact h
    | ok nm =>
      rw [hc] at h
      cases r with
      | Err _ => simp [Agrees] at h
      | Ok i => simp only [WP.spec_ok]; exact h


theorem w8_zero (x : Std.U8) : w8 x = 0 ↔ x.val = 0 := by
  rw [← w8_toNat]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.mp (by rw [h]; rfl)⟩

theorem bs_contains0 (l : List Std.U8) :
    (bs l).data.contains 0 = (l.map (·.val)).contains 0 := by
  rw [Bool.eq_iff_iff]
  simp only [bs, Array.contains_iff_mem, List.mem_toArray, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (w8_zero x).mp h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (w8_zero x).mpr h⟩

/-- The specification's point-format step, then ALPN. -/
def fmtSpec (offered : List ByteArray) (sfm sal : Option ByteArray) :
    Except Tls.Spec.AlertDescription (Option ByteArray) := do
  match sfm with
  | some formats =>
    let list ← Reader.run (Reader.lift (Decoder.vector 1 255)) formats
    Tls.Spec.ensure (list.data.contains 0) .illegalParameter
  | none => pure ()
  alpnSpec offered sal

theorem fmt_tail_spec (fm al : Option (Slice Std.U8)) (alpn : Slice (Slice Std.U8))
    (K : Except Tls.Spec.AlertDescription (Option ByteArray))
    (hK : K = fmtSpec (offeredOf alpn) (fm.map fun s => bs s.val) (al.map fun s => bs s.val)) :
    (match (generalizing := false) fm with
     | none =>
       match (generalizing := false) al with
       | none => ok (core.result.Result.Ok none)
       | some data => do
         let r ← tls12.handshake.chosen_protocol data alpn
         match r with
         | core.result.Result.Ok i => ok (core.result.Result.Ok (some i))
         | core.result.Result.Err e1 => ok (core.result.Result.Err e1)
     | some formats => do
       let r ← codec.Reader.new formats
       let (r1, r2) ← codec.Reader.vector r 1#usize 1#usize 255#usize
       let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
       match cf with
       | core.ops.control_flow.ControlFlow.Continue val =>
         let r3 ← codec.Reader.finish r2
         let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
         match cf1 with
         | core.ops.control_flow.ControlFlow.Continue _ =>
           let b ← core.slice.Slice.contains core.cmp.PartialEqU8 val tls12.messages.UNCOMPRESSED
           if b
           then
             match (generalizing := false) al with
             | none => ok (core.result.Result.Ok none)
             | some data => do
               let r4 ← tls12.handshake.chosen_protocol data alpn
               match r4 with
               | core.result.Result.Ok i => ok (core.result.Result.Ok (some i))
               | core.result.Result.Err e1 => ok (core.result.Result.Err e1)
           else
             let e1 ← tls12.handshake.illegal error.Reason.PointFormat
             ok (core.result.Result.Err e1)
         | core.ops.control_flow.ControlFlow.Break residual =>
           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
             (Option Std.Usize) (core.convert.FromSame error.Error) residual
       | core.ops.control_flow.ControlFlow.Break residual =>
         core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
           (Option Std.Usize) (core.convert.FromSame error.Error) residual) ⦃ r =>
      Agrees (AlpnRel alpn) r K ⦄ := by
  subst hK
  cases fm with
  | none => exact alpn_tail_spec al alpn _ rfl
  | some formats =>
    simp only [Option.map_some, fmtSpec]
    rw [new_eq]
    simp only [bind_ok]
    apply WP.spec_bind (MessageP.vector_reads (start formats) 1#usize 1#usize 255#usize 1 255
      (start_wf formats) rfl rfl (by decide))
    rintro ⟨r1, r2⟩ h1
    have hc0 : (⟨bs formats.val, 0⟩ : Cursor) = cur (start formats) := rfl
    rw [run_eq, hc0, lift_run]
    cases r1 with
    | Err err =>
      obtain ⟨de, hrun, hE⟩ := h1
      question
      rw [hrun]
      exact hE
    | Ok val =>
      obtain ⟨lb, hrun, hlb, hin2, hw2⟩ := h1
      question
      rw [hrun]
      simp only
      apply WP.spec_bind (finish_spec r2)
      intro r3 h3
      have hsz : (cur r2).buf.size = (bs formats.val).size := by simp [cur, hin2, start]
      cases r3 with
      | Err err =>
        obtain ⟨hne3, hE⟩ := h3
        question
        rw [← hsz, ite_of_neg hne3, ex_err_bind]
        exact hE
      | Ok u =>
        question
        rw [← hsz, ite_of_pos h3, ex_ok_bind, ChecksP.contains8]
        simp only [bind_ok, ← hlb, bs_contains0]
        have hu : tls12.messages.UNCOMPRESSED.val = 0 := by
          unfold tls12.messages.UNCOMPRESSED; rfl
        rw [hu]
        cases hb : (val.val.map (·.val)).contains 0 with
        | true =>
          simp only [ite_true, ensure_true, ex_ok_bind]
          exact alpn_tail_spec al alpn _ rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false, ensure_false, ex_err_bind,
            tls12.handshake.illegal, error.Error.illegal, bind_ok, WP.spec_ok]
          rfl


theorem empty_renegotiation_eq (info : Slice Std.U8) :
    tls12.handshake.empty_renegotiation info =
      ok (Tls.Spec.bytesEq (bs info.val) ⟨#[0]⟩) := by
  have h0 : (⟨#[0]⟩ : ByteArray) = bs [0#u8] := rfl
  rw [h0, ChecksP.bytesEq_bs]
  unfold tls12.handshake.empty_renegotiation
  by_cases hl : Slice.len info = 1#usize
  · have hl' : info.val.length = 1 := by
      have := congrArg (·.val) hl; simpa using this
    obtain ⟨x, hx⟩ : ∃ x, info.val = [x] := by
      match h : info.val, hl' with
      | [x], _ => exact ⟨x, rfl⟩
    simp only [hl, ite_true, core.slice.Slice.first, hx, List.head?_cons,
      core.option.OptionShared0T.copied, core.option.Option.unwrap_or_default, bind_ok]
    congr 1
    simp only [List.cons.injEq, and_true]
  · simp only [hl, ite_false]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h
    apply hl
    apply UScalar.val_eq_imp
    simp [h]

/-- The specification's renegotiation step, then the rest. -/
def renegSpec (offered : List ByteArray) (sri sfm sal : Option ByteArray) :
    Except Tls.Spec.AlertDescription (Option ByteArray) := do
  match sri with
  | some info => Tls.Spec.ensure (Tls.Spec.bytesEq info ⟨#[0]⟩) .handshakeFailure
  | none => pure ()
  fmtSpec offered sfm sal

theorem reneg_tail_spec (ri fm al : Option (Slice Std.U8)) (alpn : Slice (Slice Std.U8))
    (K : Except Tls.Spec.AlertDescription (Option ByteArray))
    (hK : K = renegSpec (offeredOf alpn) (ri.map fun s => bs s.val) (fm.map fun s => bs s.val)
      (al.map fun s => bs s.val)) :
    (do
    match (generalizing := false) ri with
    | none =>
      match (generalizing := false) fm with
      | none =>
        match (generalizing := false) al with
        | none => ok (core.result.Result.Ok none)
        | some data =>
          let r ← tls12.handshake.chosen_protocol data alpn
          match r with
          | core.result.Result.Ok i =>
            ok (core.result.Result.Ok (some i))
          | core.result.Result.Err e1 => ok (core.result.Result.Err e1)
      | some formats =>
        let r ← codec.Reader.new formats
        let (r1, r2) ←
          codec.Reader.vector r 1#usize 1#usize 255#usize
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let r3 ← codec.Reader.finish r2
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let b ←
              core.slice.Slice.contains core.cmp.PartialEqU8 val
                tls12.messages.UNCOMPRESSED
            if b
            then
              match (generalizing := false) al with
              | none => ok (core.result.Result.Ok none)
              | some data =>
                let r4 ← tls12.handshake.chosen_protocol data alpn
                match r4 with
                | core.result.Result.Ok i =>
                  ok (core.result.Result.Ok (some i))
                | core.result.Result.Err e1 =>
                  ok (core.result.Result.Err e1)
            else
              let e1 ←
                tls12.handshake.illegal error.Reason.PointFormat
              ok (core.result.Result.Err e1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option Std.Usize) (core.convert.FromSame error.Error)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option Std.Usize) (core.convert.FromSame error.Error)
            residual
    | some info =>
      let b ← tls12.handshake.empty_renegotiation info
      if b
      then
        match (generalizing := false) fm with
        | none =>
          match (generalizing := false) al with
          | none => ok (core.result.Result.Ok none)
          | some data =>
            let r ← tls12.handshake.chosen_protocol data alpn
            match r with
            | core.result.Result.Ok i =>
              ok (core.result.Result.Ok (some i))
            | core.result.Result.Err e1 =>
              ok (core.result.Result.Err e1)
        | some formats =>
          let r ← codec.Reader.new formats
          let (r1, r2) ←
            codec.Reader.vector r 1#usize 1#usize 255#usize
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r3 ← codec.Reader.finish r2
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let b1 ←
                core.slice.Slice.contains core.cmp.PartialEqU8 val
                  tls12.messages.UNCOMPRESSED
              if b1
              then
                match (generalizing := false) al with
                | none => ok (core.result.Result.Ok none)
                | some data =>
                  let r4 ← tls12.handshake.chosen_protocol data alpn
                  match r4 with
                  | core.result.Result.Ok i =>
                    ok (core.result.Result.Ok (some i))
                  | core.result.Result.Err e1 =>
                    ok (core.result.Result.Err e1)
              else
                let e1 ←
                  tls12.handshake.illegal error.Reason.PointFormat
                ok (core.result.Result.Err e1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option Std.Usize) (core.convert.FromSame error.Error)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option Std.Usize) (core.convert.FromSame error.Error)
              residual
      else
        ok (core.result.Result.Err (error.Error.Local
          error.AlertDescription.HandshakeFailure
          error.Reason.Renegotiation))) ⦃ r =>
      Agrees (AlpnRel alpn) r K ⦄ := by
  subst hK
  cases ri with
  | none => exact fmt_tail_spec fm al alpn _ rfl
  | some info =>
    simp only [Option.map_some, renegSpec, empty_renegotiation_eq, bind_ok]
    cases hb : Tls.Spec.bytesEq (bs info.val) ⟨#[0]⟩ with
    | true =>
      simp only [ite_true, ensure_true, ex_ok_bind]
      exact fmt_tail_spec fm al alpn _ rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, ensure_false, ex_err_bind, WP.spec_ok]
      rfl


theorem check_eq (o : Tls.Spec.Tls12.Offer) (sx : Tls.Spec.Tls12.ServerHelloExtensions) :
    Tls.Spec.Tls12.checkExtensions o sx =
      (Tls.Spec.ensure (!((sx.serverName && !o.serverName) || (sx.statusRequest && !o.statusRequest)))
        .unsupportedExtension >>= fun _ =>
      Tls.Spec.ensure sx.extendedMasterSecret .handshakeFailure >>= fun _ =>
      renegSpec o.alpn sx.renegotiationInfo sx.ecPointFormats sx.alpn) := rfl

/-- `check_extensions`: the checks of RFC 6066, 7627, 5746, 8422 and 7301, in the client's order. -/
theorem check_extensions_spec (x : tls12.messages.ServerHelloExtensions)
    (sx : Tls.Spec.Tls12.ServerHelloExtensions) (h : ExtRel x sx) (offer : tls12.handshake.Offer12)
    (alpn : Slice (Slice Std.U8)) (o : Tls.Spec.Tls12.Offer)
    (hsn : o.serverName = offer.server_name) (hsr : o.statusRequest = offer.status_request)
    (hal : o.alpn = offeredOf alpn) :
    tls12.handshake.check_extensions x offer alpn ⦃ r =>
      Agrees (AlpnRel alpn) r (Tls.Spec.Tls12.checkExtensions o sx) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [check_eq, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, hsn, hsr, hal]
  unfold tls12.handshake.check_extensions
  split_ifs <;> first
    | (exact reneg_tail_spec x.renegotiation_info x.ec_point_formats x.alpn alpn _
        (by simp_all [ensure_true, ex_ok_bind]))
    | (simp_all [tls12.messages.unsupported, ensure_true, ensure_false, ex_ok_bind, ex_err_bind,
        WP.spec_ok, Agrees]; rfl)


/-! ## The ServerHello message -/

theorem bs_drop (l : List Std.U8) (n : Nat) : bs (l.drop n) = (bs l).extract n (bs l).size := by
  apply ByteArray.ext
  simp [bs, List.map_drop, ByteArray.size]

theorem bytesEq_comm (a b : ByteArray) : Tls.Spec.bytesEq a b = Tls.Spec.bytesEq b a := by
  rw [Bool.eq_iff_iff]
  simp only [Tls.Spec.bytesEq, beq_iff_eq]
  exact ⟨Eq.symm, Eq.symm⟩

/-- The TLS 1.2 suites this client implements, by code. -/
def codes12 : List Nat := [49196, 49195, 52393, 49200, 49199, 52392]

/-- A suite's code. -/
def code12 : tls12.CipherSuite12 → Nat
  | .EcdheEcdsaAes256GcmSha384 => 49196
  | .EcdheEcdsaAes128GcmSha256 => 49195
  | .EcdheEcdsaChaCha20Poly1305Sha256 => 52393
  | .EcdheRsaAes256GcmSha384 => 49200
  | .EcdheRsaAes128GcmSha256 => 49199
  | .EcdheRsaChaCha20Poly1305Sha256 => 52392

theorem from_code_spec (c : Std.U16) :
    tls12.CipherSuite12.from_code c ⦃ o => match o with
      | some s => code12 s = c.val
      | none => c.val ∉ codes12 ⦄ := by
  unfold tls12.CipherSuite12.from_code
  split
  case h_7 n0 n1 n2 n3 n4 n5 =>
    have m0 : c.val ≠ 49196 := MessageP.ne16 n0
    have m1 : c.val ≠ 49195 := MessageP.ne16 n1
    have m2 : c.val ≠ 52393 := MessageP.ne16 n2
    have m3 : c.val ≠ 49200 := MessageP.ne16 n3
    have m4 : c.val ≠ 49199 := MessageP.ne16 n4
    have m5 : c.val ≠ 52392 := MessageP.ne16 n5
    simp [codes12, m0, m1, m2, m3, m4, m5]
  all_goals simp only [WP.spec_ok, code12]; rfl


section Hello

open TlsClient.ScheduleP (HashLaw slice_lt)

variable {P H K E D : Type} {inst : prf.PrfProvider P H K E D} {p : P}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

/-- The suites a dual client offers for TLS 1.2, by code. -/
def suitesOf (offer : tls12.handshake.Offer12) : List Nat :=
  (offer.suites.val.take offer.n_suites.val).map (·.val)

/-- What `server_hello` leaves, against `Tls.Spec.Tls12.onServerHello`: the suite, the server's
random, the status and ALPN answers, and a transcript of the ClientHello and this message. -/
def HelloOut (Abs : suite.HashAlg → List Std.U8 → H → Prop) (alpn : Slice (Slice Std.U8))
    (offer : tls12.handshake.Offer12) (ch msg : Slice Std.U8) :
    core.result.Result (tls12.handshake.State12 P H K E D) error.Error →
      Except Tls.Spec.AlertDescription Tls.Spec.Tls12.Accepted → Prop
  | .Ok (.WaitCertificate b), .ok acc =>
    code12 b.suite = acc.cipherSuite ∧ bs b.server_random.val = acc.serverRandom ∧
      b.status_acked = acc.statusAcked ∧ AlpnRel alpn b.alpn acc.alpn ∧
      b.client_random = offer.client_random ∧ tls12.CipherSuite12.hash b.suite = ok b.transcript.alg ∧
      Abs b.transcript.alg (ch.val ++ msg.val) b.transcript.hash
  | .Err e, .error a => errAlert e = some a
  | _, _ => False

/-- `server_hello`: RFC 5246 section 7.4.1.3's ServerHello, read and checked as
`Tls.Spec.Tls12.onServerHello` does, for every message. -/
theorem server_hello_spec (hlaw : HashLaw inst.providerProviderInst p Abs)
    (offer : tls12.handshake.Offer12) (alpn : Slice (Slice Std.U8)) (ch msg : Slice Std.U8)
    (o : Tls.Spec.Tls12.Offer) (hcs : o.cipherSuites = suitesOf offer)
    (hn : offer.n_suites.val ≤ 6) (hknown : ∀ c ∈ suitesOf offer, c ∈ codes12)
    (hsn : o.serverName = offer.server_name) (hsr : o.statusRequest = offer.status_request)
    (hal : o.alpn = offeredOf alpn) (hlen : ch.length + msg.length < 2 ^ 64) :
    tls12.handshake.server_hello inst p offer alpn ch msg ⦃ r =>
      HelloOut Abs alpn offer ch msg r (Tls.Spec.Tls12.onServerHello o (bs msg.val)) ⦄ := by
  unfold tls12.handshake.server_hello Tls.Spec.Tls12.onServerHello
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, bs_size]
  by_cases h4 : 4 ≤ msg.length
  · have h4' : (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    simp only [h4', ite_true, bind_ok]
    rw [ensure_true' (by simpa [Slice.length] using h4), ex_ok_bind]
    have hbody : (bs msg.val).extract 4 msg.val.length = bs (msg.drop 4#usize).val := by
      rw [show (msg.drop 4#usize).val = msg.val.drop 4 by simp [Slice.drop], bs_drop, bs_size]
    rw [hbody]
    apply WP.spec_bind (decode_server_hello_spec (msg.drop 4#usize))
    intro r hr
    cases hR : Reader.run Tls.Spec.Tls12.decodeServerHelloBody (bs (msg.drop 4#usize).val) with
    | error a =>
      rw [hR] at hr
      cases r with
      | Ok _ => simp [Agrees] at hr
      | Err err =>
        question
        rw [ex_err_bind]
        exact hr
    | ok sh' =>
      rw [hR] at hr
      cases r with
      | Err _ => simp [Agrees] at hr
      | Ok x =>
        obtain ⟨hv, hrnd, hrl, hcs', hcm, hext⟩ := hr
        question
        rw [ex_ok_bind]
        unfold Tls.Spec.Tls12.checkServerHello
        have h771 : messages.TLS12.val = 771 := by unfold messages.TLS12; rfl
        by_cases hver : x.legacy_version.val = 771
        · have hb : (x.legacy_version != messages.TLS12) = false := by
            simp only [bne_eq_false_iff_eq]
            exact UScalar.val_eq_imp _ _ (by rw [hver, h771])
          rw [hb, ensure_true' (by rw [← hv, hver]; rfl), ex_ok_bind]
          simp only [Bool.false_eq_true, ite_false]
          have hr32 : (24#usize : Std.Usize) ≤ 32#usize ∧ (32#usize : Std.Usize) ≤ Slice.length x.random := by
            simp [Slice.length] at hrl ⊢; omega
          simp only [core.slice.index.SliceIndexRangeUsizeSlice.get, hr32, and_self, ite_true, bind_ok,
            core.option.Option.unwrap_or_default]
          generalize htl : (Slice.from (x.random.val.slice (24#usize).val (32#usize).val) _ : Slice Std.U8) = tail
          have ht : bs tail.val = sh'.random.extract 24 32 := by
            have htv : tail.val = x.random.val.slice 24 (24 + 8) := by
              rw [← htl, Slice.from_val]; rfl
            rw [htv, bs_slice, hrnd]
          have hany : Tls.Spec.downgradeSentinels.any (Tls.Spec.bytesEq (sh'.random.extract 24 32)) =
            (Tls.Spec.bytesEq ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01]⟩
                (sh'.random.extract 24 32) ||
              Tls.Spec.bytesEq ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x00]⟩
                (sh'.random.extract 24 32)) := by
            simp [Tls.Spec.downgradeSentinels, bytesEq_comm]
          rw [hany]
          step as ⟨a0, ha0⟩
          have h0 : bs a0.val = ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01]⟩ := by
            rw [ha0]; apply ByteArray.ext; simp [bs, checks.DOWNGRADE_SENTINELS, Array.make, w8_ofNat]
          simp only [lift, bind_ok, ChecksP.slice_eq8]
          rw [show (Array.to_slice a0).val = a0.val by simp [Array.to_slice], h0, ht]
          cases hb0 : Tls.Spec.bytesEq ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01]⟩
              (sh'.random.extract 24 32) with
          | true =>
            simp only [ite_true, Bool.true_or, Bool.not_true, ensure_false, ex_err_bind,
              tls12.handshake.illegal, error.Error.illegal, bind_ok, WP.spec_ok]
            rfl
          | false =>
            simp only [Bool.false_eq_true, ite_false, Bool.false_or]
            step as ⟨a1, ha1⟩
            have h1 : bs a1.val = ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x00]⟩ := by
              rw [ha1]; apply ByteArray.ext; simp [bs, checks.DOWNGRADE_SENTINELS, Array.make, w8_ofNat]
            rw [show (Array.to_slice a1).val = a1.val by simp [Array.to_slice], h1]
            cases hb1 : Tls.Spec.bytesEq ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x00]⟩
                (sh'.random.extract 24 32) with
            | true =>
              simp only [ite_true, Bool.not_true, ensure_false, ex_err_bind,
                tls12.handshake.illegal, error.Error.illegal, bind_ok, WP.spec_ok]
              rfl
            | false =>
              simp only [Bool.false_eq_true, ite_false, Bool.not_false, ensure_true, ex_ok_bind]
              apply WP.spec_bind (from_code_spec x.cipher_suite)
              intro o2 ho2
              cases o2 with
              | none =>
                have hnot : o.cipherSuites.contains sh'.cipherSuite = false := by
                  rw [hcs, ← hcs']
                  cases hc : (suitesOf offer).contains x.cipher_suite.val with
                  | false => rfl
                  | true => exact absurd (hknown _ (List.contains_iff_mem.mp hc)) ho2
                simp only [hnot, ensure_false, ex_err_bind, tls12.handshake.illegal, error.Error.illegal,
                  bind_ok, WP.spec_ok]
                rfl
              | some suite =>
                simp only [tls12.handshake.Offer12.impl.suites, lift, bind_ok]
                step with PrfP.get_range_to_spec (Array.to_slice offer.suites) offer.n_suites
                  (by simp [Array.to_slice, Slice.length]; omega) as ⟨oo, t, hoo, ht2, htl⟩
                subst hoo
                simp only [core.option.Option.unwrap_or_default, bind_ok, ChecksP.contains16]
                have hct : ChecksP.nats t = suitesOf offer := by
                  simp [ChecksP.nats, ht2, suitesOf, Array.to_slice]
                rw [hct, hcs, ← hcs']
                cases hc : (suitesOf offer).contains x.cipher_suite.val with
                | false =>
                  simp only [Bool.false_eq_true, ite_false, ensure_false, ex_err_bind,
                    tls12.handshake.illegal, error.Error.illegal, bind_ok, WP.spec_ok]
                  rfl
                | true =>
                  simp only [ite_true, ensure_true, ex_ok_bind]
                  by_cases hcomp : x.compression.val = 0
                  · have hb : (x.compression != 0#u8) = false := by
                      simp only [bne_eq_false_iff_eq]
                      exact UScalar.val_eq_imp _ _ (by rw [hcomp]; rfl)
                    rw [hb, ensure_true' (by rw [← hcm]; exact hcomp), ex_ok_bind]
                    simp only [Bool.false_eq_true, ite_false]
                    apply WP.spec_bind (check_extensions_spec x.extensions sh'.extensions hext offer alpn o
                      hsn hsr hal)
                    intro r1 h1
                    cases hC : Tls.Spec.Tls12.checkExtensions o sh'.extensions with
                    | error a =>
                      rw [hC] at h1
                      cases r1 with
                      | Ok _ => simp [Agrees] at h1
                      | Err err =>
                        question
                        rw [ex_err_bind]
                        exact h1
                    | ok al =>
                      rw [hC] at h1
                      cases r1 with
                      | Err _ => simp [Agrees] at h1
                      | Ok val =>
                        question
                        rw [ex_ok_bind]
                        rcases hsm : Array.to_slice_mut (Array.repeat 32#usize 0#u8) with ⟨s3, back⟩
                        simp only [Array.to_slice_mut, Prod.mk.injEq] at hsm
                        obtain ⟨hs3, hback⟩ := hsm
                        have hrl' : s3.length = x.random.length := by
                          rw [← hs3]; simp [Array.to_slice, Slice.length] at hrl ⊢; omega
                        step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 x.random
                          hrl' as ⟨s4, hs4⟩
                        obtain ⟨alg, halg⟩ : ∃ alg, suite.hash = ok alg := by
                          cases suite <;> exact ⟨_, rfl⟩
                        rw [halg, bind_ok]
                        unfold transcript.start
                        step with hlaw.new alg as ⟨h0, hh0⟩
                        step with hlaw.update alg [] h0 ch hh0 (by simpa using slice_lt ch) as ⟨h1', hh1⟩
                        unfold transcript.Transcript.update
                        step with hlaw.update alg ch.val h1' msg hh1 (by simp only [Slice.length] at hlen ⊢; omega)
                          as ⟨h2, hh2⟩
                        have hsr' : (back s4).val = x.random.val := by
                          rw [← hback, hs4, Array.from_slice_val _ _ (by simp [Slice.length] at hrl ⊢; omega)]
                        exact ⟨ho2, by rw [hsr', hrnd], hext.2.1, h1, rfl, halg, hh2⟩
                  · have hb : (x.compression != 0#u8) = true := by
                      simp only [bne_iff_ne, ne_eq]
                      intro h; apply hcomp; rw [h]; rfl
                    rw [hb, ensure_false' (by rw [← hcm]; exact hcomp), ex_err_bind]
                    simp only [ite_true, tls12.handshake.illegal, error.Error.illegal, bind_ok,
                      WP.spec_ok]
                    rfl
        · have hb : (x.legacy_version != messages.TLS12) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro h; apply hver; rw [h, h771]
          rw [hb, ensure_false' (by rw [← hv]; exact hver), ex_err_bind, ex_err_bind]
          simp only [ite_true, WP.spec_ok]
          rfl
  · have h4' : ¬ (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    simp only [h4', ite_false, bind_ok, tls12.handshake.unexpected, error.Error.unexpected,
      WP.spec_ok]
    rw [ensure_false' (by simpa [Slice.length] using h4), ex_err_bind]
    rfl

/-- RFC 9846 section 4.1.3's downgrade protection in the specification: a TLS 1.2 ServerHello whose
random ends in a sentinel is refused with `illegal_parameter`. -/
theorem sentinel_refused (o : Tls.Spec.Tls12.Offer) (msg : ByteArray) (sh : Tls.Spec.Tls12.ServerHello)
    (h4 : 4 ≤ msg.size)
    (hd : Reader.run Tls.Spec.Tls12.decodeServerHelloBody (msg.extract 4 msg.size) = .ok sh)
    (hv : sh.serverVersion = Tls.Spec.Tls12.tls12)
    (hs : Tls.Spec.downgradeSentinels.any (Tls.Spec.bytesEq (sh.random.extract 24 32)) = true) :
    Tls.Spec.Tls12.onServerHello o msg = .error .illegalParameter := by
  unfold Tls.Spec.Tls12.onServerHello Tls.Spec.Tls12.checkServerHello
  rw [ensure_true' h4, ex_ok_bind, hd, ex_ok_bind, ensure_true' hv, ex_ok_bind, hs]
  rfl

/-- The client refuses such a ServerHello with `illegal_parameter`. -/
theorem server_hello_sentinel (hlaw : HashLaw inst.providerProviderInst p Abs)
    (offer : tls12.handshake.Offer12) (alpn : Slice (Slice Std.U8)) (ch msg : Slice Std.U8)
    (o : Tls.Spec.Tls12.Offer) (hcs : o.cipherSuites = suitesOf offer)
    (hn : offer.n_suites.val ≤ 6) (hknown : ∀ c ∈ suitesOf offer, c ∈ codes12)
    (hsn : o.serverName = offer.server_name) (hsr : o.statusRequest = offer.status_request)
    (hal : o.alpn = offeredOf alpn) (hlen : ch.length + msg.length < 2 ^ 64)
    (sh : Tls.Spec.Tls12.ServerHello) (h4 : 4 ≤ (bs msg.val).size)
    (hd : Reader.run Tls.Spec.Tls12.decodeServerHelloBody ((bs msg.val).extract 4 (bs msg.val).size) =
      .ok sh)
    (hv : sh.serverVersion = Tls.Spec.Tls12.tls12)
    (hs : Tls.Spec.downgradeSentinels.any (Tls.Spec.bytesEq (sh.random.extract 24 32)) = true) :
    tls12.handshake.server_hello inst p offer alpn ch msg ⦃ r =>
      ∃ e, r = .Err e ∧ errAlert e = some .illegalParameter ⦄ := by
  apply WP.spec_mono (server_hello_spec (Abs := Abs) hlaw offer alpn ch msg o hcs hn hknown hsn hsr
    hal hlen)
  intro r hr
  rw [sentinel_refused o _ sh h4 hd hv hs] at hr
  cases r with
  | Ok st => cases st <;> simp [HelloOut] at hr
  | Err e => exact ⟨e, rfl, hr⟩

end Hello

end TlsClient.Hello12P
