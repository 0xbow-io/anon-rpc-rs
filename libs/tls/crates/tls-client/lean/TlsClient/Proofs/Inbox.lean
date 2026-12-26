import TlsClient.Proofs.Driver12
import TlsClient.Proofs.Machine
import Tls.Spec.Dual

/-!
# The dual client's first records

Before the server's first handshake message is whole, `Inbox` keeps the server's octets and the
handshake octets among them. `peek_version` reads the version that a ServerHello chooses, as
`Tls.Spec.Dual.selects12` does.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.InboxP

open TlsClient.CodecP

/-! ## The decoder -/

theorem run_bind_ok {α β : Type} {d : Tls.Spec.Decoder α} {f : α → Tls.Spec.Decoder β}
    {c c1 : Tls.Spec.Cursor} {a : α} (h : StateT.run d c = .ok (a, c1)) :
    StateT.run (d >>= f) c = StateT.run (f a) c1 := by
  simp only [StateT.run_bind, h]; rfl

theorem run_bind_err {α β : Type} {d : Tls.Spec.Decoder α} {f : α → Tls.Spec.Decoder β}
    {c : Tls.Spec.Cursor} {e : Tls.Spec.DecodeError} (h : StateT.run d c = .error e) :
    StateT.run (d >>= f) c = .error e := by
  simp only [StateT.run_bind, h]; rfl

theorem run_remaining (c : Tls.Spec.Cursor) :
    StateT.run Tls.Spec.Decoder.remaining c = .ok (c.buf.size - c.pos, c) := rfl

/-- `withoutVersions`'s verdict, `false` on an error. -/
def wv (n : Nat) (c : Tls.Spec.Cursor) : Bool :=
  match StateT.run (Tls.Spec.Dual.withoutVersions n) c with
  | .ok (v, _) => v
  | .error _ => false

theorem wv_zero (c : Tls.Spec.Cursor) : wv 0 c = true := rfl

theorem wv_empty (n : Nat) (c : Tls.Spec.Cursor) (h : c.buf.size - c.pos = 0) : wv n c = true := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold wv Tls.Spec.Dual.withoutVersions
    rw [run_bind_ok (run_remaining c), h]; rfl

theorem wv_u16_err (n : Nat) (c : Tls.Spec.Cursor) (h : c.buf.size - c.pos ≠ 0)
    {e : Tls.Spec.DecodeError} (hu : StateT.run Tls.Spec.Decoder.u16 c = .error e) :
    wv (n + 1) c = false := by
  unfold wv Tls.Spec.Dual.withoutVersions
  rw [run_bind_ok (run_remaining c)]
  simp only [h, if_false]
  rw [run_bind_err hu]

theorem wv_vector_err (n : Nat) (c c1 : Tls.Spec.Cursor) (h : c.buf.size - c.pos ≠ 0) (t : Nat)
    (hu : StateT.run Tls.Spec.Decoder.u16 c = .ok (t, c1)) {e : Tls.Spec.DecodeError}
    (hv : StateT.run (Tls.Spec.Decoder.vector 0 (2 ^ 16 - 1)) c1 = .error e) :
    wv (n + 1) c = false := by
  unfold wv Tls.Spec.Dual.withoutVersions
  rw [run_bind_ok (run_remaining c)]
  simp only [h, if_false]
  rw [run_bind_ok hu, run_bind_err hv]

theorem wv_step (n : Nat) (c c1 c2 : Tls.Spec.Cursor) (h : c.buf.size - c.pos ≠ 0) (t : Nat)
    (hu : StateT.run Tls.Spec.Decoder.u16 c = .ok (t, c1)) {v : ByteArray}
    (hv : StateT.run (Tls.Spec.Decoder.vector 0 (2 ^ 16 - 1)) c1 = .ok (v, c2)) :
    wv (n + 1) c = if t = Tls.Spec.ExtensionType.supportedVersions then false else wv n c2 := by
  conv_lhs => unfold wv Tls.Spec.Dual.withoutVersions
  rw [run_bind_ok (run_remaining c)]
  simp only [h, if_false]
  rw [run_bind_ok hu, run_bind_ok hv]
  by_cases ht : t = Tls.Spec.ExtensionType.supportedVersions
  · simp only [ht, if_true]; rfl
  · simp only [ht, if_false]; rfl

theorem take_pos {n : Nat} {c c1 : Tls.Spec.Cursor} {b : ByteArray}
    (h : StateT.run (Tls.Spec.Decoder.take n) c = .ok (b, c1)) :
    c1.buf = c.buf ∧ c1.pos = c.pos + n := by
  rw [take_run] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact ⟨rfl, rfl⟩
  · cases h

theorem uint_pos {w : Nat} {c c1 : Tls.Spec.Cursor} {v : Nat}
    (h : StateT.run (Tls.Spec.Decoder.uint w) c = .ok (v, c1)) :
    c1.buf = c.buf ∧ c1.pos = c.pos + w := by
  rw [uint_run] at h
  split at h
  · rename_i b c' hb
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact take_pos hb
  · cases h

theorem vector_pos {f m : Nat} {c c1 : Tls.Spec.Cursor} {b : ByteArray}
    (h : StateT.run (Tls.Spec.Decoder.vector f m) c = .ok (b, c1)) :
    c1.buf = c.buf ∧ c.pos + Tls.Spec.lengthWidth m ≤ c1.pos := by
  rw [vector_run] at h
  split at h
  · rename_i len c' hu
    obtain ⟨u1, u2⟩ := uint_pos hu
    split at h
    · split at h
      · obtain ⟨t1, t2⟩ := take_pos h
        exact ⟨t1.trans u1, by omega⟩
      · cases h
    · cases h
  · cases h

theorem lw_65535 : Tls.Spec.lengthWidth (2 ^ 16 - 1) = 2 := by decide

theorem cur_size (r : codec.Reader) : (cur r).buf.size = r.input.length := by
  simp [cur, Slice.length]

/-! ## `found` and the loop -/

theorem hsv : messages.extension_type.SUPPORTED_VERSIONS.val =
    Tls.Spec.ExtensionType.supportedVersions := by
  simp [messages.extension_type.SUPPORTED_VERSIONS, Tls.Spec.ExtensionType.supportedVersions]

/-- The unread octets of a reader. -/
def rem (r : codec.Reader) : Nat := r.input.length - r.pos.val

/-- `found`: whether the next extension is malformed or "supported_versions"; when it is
neither, the reader is past it. -/
theorem found_spec (br : codec.Reader) (hw : Wf br) (hne : rem br ≠ 0) (n : Nat) :
    inbox.found br ⦃ p => (p.1 = true → wv (n + 1) (cur br) = false) ∧
      (p.1 = false → Wf p.2 ∧ p.2.input = br.input ∧ rem p.2 + 4 ≤ rem br ∧
        wv (n + 1) (cur br) = wv n (cur p.2)) ⦄ := by
  have hne' : (cur br).buf.size - (cur br).pos ≠ 0 := by
    rw [cur_size]; exact hne
  unfold inbox.found
  apply WP.spec_bind (u16_spec br hw)
  rintro ⟨r1, br1⟩ h1
  cases r1 with
  | Err e =>
    obtain ⟨de, hde, -⟩ := h1
    show ok (true, br1) ⦃ _ ⦄
    rw [WP.spec_ok]
    exact ⟨fun _ => wv_u16_err n _ hne' hde, fun h => by cases h⟩
  | Ok t =>
    obtain ⟨tv, hu, htv, hin1, hw1⟩ := h1
    apply WP.spec_bind (vector_spec br1 2#usize 0#usize 65535#usize hw1 (by decide))
    rintro ⟨r2, br2⟩ h2
    cases r2 with
    | Err e =>
      obtain ⟨de, hde, -⟩ := h2
      simp only [uncurry_apply_pair, core.result.Result.is_err, bind_ok, ite_true, WP.spec_ok]
      exact ⟨fun _ => wv_vector_err n _ _ hne' tv hu hde, fun h => by cases h⟩
    | Ok blk =>
      obtain ⟨bv, hv, -, hin2, hw2⟩ := h2
      simp only [uncurry_apply_pair, core.result.Result.is_err, bind_ok, Bool.false_eq_true, ite_false, WP.spec_ok]
      have hstep := wv_step n _ _ _ hne' tv hu hv
      have hp1 := uint_pos (c := cur br) (w := 2) hu
      have hp2 := vector_pos hv
      have hlw : Tls.Spec.lengthWidth (65535#usize).val = 2 := by decide
      have h43 : (t = messages.extension_type.SUPPORTED_VERSIONS) ↔
          tv = Tls.Spec.ExtensionType.supportedVersions := by
        rw [← htv]
        constructor
        · intro h; rw [h]; exact hsv
        · intro h; apply UScalar.eq_of_val_eq; rw [h]; exact hsv.symm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : tv = Tls.Spec.ExtensionType.supportedVersions := h43.mp (of_decide_eq_true h)
        rw [hstep, if_pos this]
      · have : tv ≠ Tls.Spec.ExtensionType.supportedVersions := fun e =>
          absurd (decide_eq_true (h43.mpr e)) (by rw [h]; simp)
        refine ⟨hw2, hin2.trans hin1, ?_, by rw [hstep, if_neg this]⟩
        unfold rem
        have e1 : (cur br1).pos = br1.pos.val := rfl
        have e2 : (cur br2).pos = br2.pos.val := rfl
        have e0 : (cur br).pos = br.pos.val := rfl
        have l1 : br2.input.length = br.input.length := by rw [hin2, hin1]
        unfold Wf at hw2
        omega

/-- The loop's measure: the unread octets while it reads TLS 1.2's extensions. -/
def loopMeasure (y : inbox.Version × codec.Reader) : Nat :=
  match y.1 with
  | .Tls12 => rem y.2 + 1
  | _ => 0

/-- `peek_version`'s loop: `withoutVersions` over the extension block. -/
theorem peek_loop_spec (r br : codec.Reader) (hw : Wf br) (n : Nat) (hn : rem br ≤ n) :
    inbox.peek_version_loop .Tls12 r br ⦃ v =>
      v = if wv n (cur br) then .Tls12 else .Tls13 ⦄ := by
  unfold inbox.peek_version_loop
  apply loop.spec_decr_nat loopMeasure
    (fun y => (y.1 = .Tls13 ∧ wv n (cur br) = false) ∨
      (y.1 = .Tls12 ∧ Wf y.2 ∧ ∃ m, rem y.2 ≤ m ∧ wv n (cur br) = wv m (cur y.2)))
  · rintro ⟨ver, b⟩ hinv
    unfold inbox.peek_version_loop.body
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, hwb, m, hm, hr⟩
    · simp only at h1; subst h1; simp only [WP.spec_ok]; rw [h2]; rfl
    · simp only at h1 hwb hm hr; subst h1
      simp only [codec.Reader.is_empty]
      by_cases he : b.pos = Slice.len b.input
      · simp only [he, decide_true, bind_ok, ite_true, WP.spec_ok]
        have h0 : (cur b).buf.size - (cur b).pos = 0 := by
          rw [cur_size]; show b.input.length - b.pos.val = 0
          rw [he, Slice.len_val]; simp
        rw [hr, wv_empty m _ h0]; rfl
      · simp only [he, decide_false, bind_ok, Bool.false_eq_true, ite_false]
        have hne : rem b ≠ 0 := by
          have hl : (Slice.len b.input).val = b.input.length := by
            simp [Slice.len_val, Slice.length]
          unfold rem; intro h0; apply he; apply UScalar.eq_of_val_eq
          unfold Wf at hwb; omega
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        apply WP.spec_bind (found_spec b hwb hne m')
        rintro ⟨fb, b1⟩ ⟨hf1, hf2⟩
        cases fb with
        | true =>
          simp only [uncurry_apply_pair, ite_true, WP.spec_ok]
          refine ⟨Or.inl ⟨by simp, by rw [hr]; exact hf1 rfl⟩, ?_⟩
          simp [loopMeasure]
        | false =>
          simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false, WP.spec_ok]
          obtain ⟨g1, -, g3, g4⟩ := hf2 rfl
          have g3' : rem b1 + 4 ≤ rem b := g3
          refine ⟨Or.inr ⟨by simp, g1, m', by omega, by rw [hr, g4]⟩, ?_⟩
          simp only [loopMeasure]; omega
  · exact Or.inr ⟨rfl, hw, n, hn, rfl⟩

/-! ## `peek_version` -/

/-- Whether a ServerHello body's random is the HelloRetryRequest's. -/
def hrrBody (b : ByteArray) : Bool :=
  decide (34 ≤ b.size) && Tls.Spec.bytesEq (b.extract 2 34) Tls.Spec.helloRetryRequestRandom

/-- `bodyWithoutVersions`'s verdict on a ServerHello body, `false` on an error. -/
def bwv (b : ByteArray) : Bool :=
  match StateT.run Tls.Spec.Dual.bodyWithoutVersions ({ buf := b, pos := 0 } : Tls.Spec.Cursor) with
  | .ok (v, _) => v
  | .error _ => false

/-- The version a ServerHello body chooses. -/
def peekOf (b : ByteArray) : inbox.Version :=
  if hrrBody b then .Retry else if bwv b then .Tls12 else .Tls13

theorem cur_start (data : Slice Std.U8) : cur (MessageP.start data) = ⟨bs data.val, 0⟩ := rfl

theorem hrr_eq (random : Slice Std.U8) :
    Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 random
      transcript.HELLO_RETRY_REQUEST_RANDOM =
      ok (Tls.Spec.bytesEq (bs random.val) Tls.Spec.helloRetryRequestRandom) := by
  simp only [Shared0Slice.Insts.CoreCmpPartialEqArray.eq]
  rw [MachineP.pairwiseEq_u8, ← MachineP.hrr_bs, ChecksP.bytesEq_bs]

theorem take_short {n : Nat} {c : Tls.Spec.Cursor} {e : Tls.Spec.DecodeError}
    (h : StateT.run (Tls.Spec.Decoder.take n) c = .error e) : c.buf.size < c.pos + n := by
  rw [take_run] at h
  split at h
  · cases h
  · omega

theorem uint_short {w : Nat} {c : Tls.Spec.Cursor} {e : Tls.Spec.DecodeError}
    (h : StateT.run (Tls.Spec.Decoder.uint w) c = .error e) : c.buf.size < c.pos + w := by
  rw [uint_run] at h
  split at h
  · cases h
  · rename_i e' he; exact take_short he

/-- `peek_version`: the version the body of a ServerHello chooses. -/
theorem peek_version_spec (body : Slice Std.U8) :
    inbox.peek_version body ⦃ v => v = peekOf (bs body.val) ⦄ := by
  have hB : (bs body.val).size = body.val.length := by simp
  unfold inbox.peek_version
  simp only [MessageP.new_eq, bind_ok]
  have c0 := cur_start body
  apply WP.spec_bind (u16_spec _ (MessageP.start_wf body))
  rintro ⟨r1, r2⟩ h1
  cases r1 with
  | Err e =>
    obtain ⟨de, hde, -⟩ := h1
    rw [c0] at hde
    have hs : (bs body.val).size < 0 + 2 := uint_short hde
    show ok inbox.Version.Tls13 ⦃ _ ⦄
    rw [WP.spec_ok]
    have h1 : hrrBody (bs body.val) = false := by simp [hrrBody]; omega
    have h2 : bwv (bs body.val) = false := by
      unfold bwv Tls.Spec.Dual.bodyWithoutVersions; rw [run_bind_err hde]
    simp [peekOf, h1, h2]
  | Ok u =>
    obtain ⟨uv, hu, -, hin2, hw2⟩ := h1
    rw [c0] at hu
    have p2 := uint_pos hu
    apply WP.spec_bind (take_spec r2 32#usize hw2)
    rintro ⟨r3, r4⟩ h3
    cases r3 with
    | Err e =>
      obtain ⟨de, hde, -⟩ := h3
      have hde' : StateT.run (Tls.Spec.Decoder.take 32) (cur r2) = .error de := hde
      have hs : (cur r2).buf.size < (cur r2).pos + 32 := take_short hde'
      show ok inbox.Version.Tls13 ⦃ _ ⦄
      rw [WP.spec_ok]
      have e2 : (cur r2).buf.size = (bs body.val).size ∧ (cur r2).pos = 2 := ⟨by rw [p2.1], by
        rw [p2.2]⟩
      have h1 : hrrBody (bs body.val) = false := by simp [hrrBody]; omega
      have h2 : bwv (bs body.val) = false := by
        unfold bwv Tls.Spec.Dual.bodyWithoutVersions; rw [run_bind_ok hu, run_bind_err hde']
      simp [peekOf, h1, h2]
    | Ok random =>
      obtain ⟨rb, ht, ⟨hrb, -⟩, hin4, hw4⟩ := h3
      have ht' : StateT.run (Tls.Spec.Decoder.take 32) (cur r2) = .ok (rb, cur r4) := ht
      have p4 := take_pos ht'
      have hsz : 2 + 32 ≤ (bs body.val).size := by
        have := (cur_size r4); have := hw4; unfold Wf at this
        have e4 : (cur r4).pos = r4.pos.val := rfl
        have : r4.input.length = body.val.length := by rw [hin4, hin2]; rfl
        rw [← p4.1, p2.1] at *; omega
      have hrbx : rb = (bs body.val).extract 2 34 := by
        rw [take_run, if_pos (by rw [p2.1, p2.2]; omega)] at ht'
        simp only [Except.ok.injEq, Prod.mk.injEq] at ht'
        rw [← ht'.1, p2.1, p2.2]
      simp only [uncurry_apply_pair]
      rw [hrr_eq, bind_ok]
      have hh : hrrBody (bs body.val) = Tls.Spec.bytesEq (bs random.val) Tls.Spec.helloRetryRequestRandom := by
        simp only [hrrBody, hrb, hrbx, decide_eq_true (show 34 ≤ (bs body.val).size by omega), Bool.true_and]
      by_cases hr : Tls.Spec.bytesEq (bs random.val) Tls.Spec.helloRetryRequestRandom = true
      · rw [if_pos hr, WP.spec_ok]; simp [peekOf, hh, hr]
      rw [if_neg hr]
      have hh0 : hrrBody (bs body.val) = false := by rw [hh]; simpa using hr
      have bw : ∀ X, bwv (bs body.val) = X → peekOf (bs body.val) = if X then .Tls12 else .Tls13 := by
        intro X hX; simp [peekOf, hh0, hX]
      have k1 : ∀ {β} (f : Unit → Tls.Spec.Decoder β), False → True := fun _ _ => trivial
      clear k1
      apply WP.spec_bind (vector_spec r4 1#usize 0#usize 32#usize hw4 (by decide))
      rintro ⟨r5, r6⟩ h5
      cases r5 with
      | Err e =>
        obtain ⟨de, hde, -⟩ := h5
        have hde' : StateT.run (Tls.Spec.Decoder.vector 0 32) (cur r4) = .error de := hde
        simp only [uncurry_apply_pair, core.result.Result.is_err, bind_ok, ite_true, WP.spec_ok]
        rw [bw false (by unfold bwv Tls.Spec.Dual.bodyWithoutVersions; rw [run_bind_ok hu,
          run_bind_ok ht', run_bind_err hde'])]; rfl
      | Ok sid =>
        obtain ⟨sv, hsv0, -, hin6, hw6⟩ := h5
        have hsv : StateT.run (Tls.Spec.Decoder.vector 0 32) (cur r4) = .ok (sv, cur r6) := hsv0
        simp only [uncurry_apply_pair, core.result.Result.is_err, bind_ok, Bool.false_eq_true,
          ite_false]
        apply WP.spec_bind (u16_spec r6 hw6)
        rintro ⟨r7, r8⟩ h7
        cases r7 with
        | Err e =>
          obtain ⟨de, hde, -⟩ := h7
          simp only [uncurry_apply_pair, core.result.Result.is_err, bind_ok, ite_true, WP.spec_ok]
          rw [bw false (by unfold bwv Tls.Spec.Dual.bodyWithoutVersions; rw [run_bind_ok hu,
            run_bind_ok ht', run_bind_ok hsv, run_bind_err hde])]; rfl
        | Ok cs =>
          obtain ⟨cv, hcv, -, hin8, hw8⟩ := h7
          simp only [uncurry_apply_pair, core.result.Result.is_err, bind_ok, Bool.false_eq_true,
            ite_false]
          apply WP.spec_bind (u8_spec r8 hw8)
          rintro ⟨r9, r10⟩ h9
          cases r9 with
          | Err e =>
            obtain ⟨de, hde, -⟩ := h9
            simp only [uncurry_apply_pair, core.result.Result.is_err, bind_ok, ite_true,
              WP.spec_ok]
            rw [bw false (by unfold bwv Tls.Spec.Dual.bodyWithoutVersions; rw [run_bind_ok hu,
              run_bind_ok ht', run_bind_ok hsv, run_bind_ok hcv, run_bind_err hde])]; rfl
          | Ok cm =>
            obtain ⟨mv, hmv, -, hin10, hw10⟩ := h9
            simp only [uncurry_apply_pair, core.result.Result.is_err, bind_ok, Bool.false_eq_true,
              ite_false, codec.Reader.is_empty]
            have hpre : StateT.run Tls.Spec.Dual.bodyWithoutVersions ⟨bs body.val, 0⟩ =
                StateT.run (do
                  if (← Tls.Spec.Decoder.remaining) = 0 then pure true
                  else
                    let block ← Tls.Spec.Decoder.vector 0 (2 ^ 16 - 1)
                    pure (match StateT.run (Tls.Spec.Dual.withoutVersions block.size)
                        ({ buf := block, pos := 0 } : Tls.Spec.Cursor) with
                      | .ok (v, _) => v
                      | .error _ => false)) (cur r10) := by
              unfold Tls.Spec.Dual.bodyWithoutVersions
              rw [run_bind_ok hu, run_bind_ok ht', run_bind_ok hsv, run_bind_ok hcv,
                run_bind_ok hmv]
              rfl
            rw [run_bind_ok (run_remaining _)] at hpre
            have hl10 : (Slice.len r10.input).val = r10.input.length := by
              simp [Slice.len_val, Slice.length]
            by_cases he : r10.pos = Slice.len r10.input
            · simp only [he, decide_true, ite_true, WP.spec_ok]
              have h0 : (cur r10).buf.size - (cur r10).pos = 0 := by
                rw [cur_size]; show r10.input.length - r10.pos.val = 0; rw [he, hl10]; simp
              rw [bw true (by unfold bwv; rw [hpre, h0]; rfl)]; rfl
            have h0 : (cur r10).buf.size - (cur r10).pos ≠ 0 := by
              rw [cur_size]; show r10.input.length - r10.pos.val ≠ 0
              intro h; apply he; apply UScalar.eq_of_val_eq; unfold Wf at hw10; omega
            simp only [he, decide_false, Bool.false_eq_true, ite_false]
            rw [if_neg h0] at hpre
            apply WP.spec_bind (vector_spec r10 2#usize 0#usize 65535#usize hw10 (by decide))
            rintro ⟨r11, r12⟩ h11
            cases r11 with
            | Err e =>
              obtain ⟨de, hde0, -⟩ := h11
              have hde : StateT.run (Tls.Spec.Decoder.vector 0 (2 ^ 16 - 1)) (cur r10) =
                .error de := hde0
              show ok inbox.Version.Tls13 ⦃ _ ⦄
              rw [WP.spec_ok]
              rw [bw false (by unfold bwv; rw [hpre, run_bind_err hde])]; rfl
            | Ok blk =>
              obtain ⟨bk, hbk0, hbb, -, -⟩ := h11
              have hbk : StateT.run (Tls.Spec.Decoder.vector 0 (2 ^ 16 - 1)) (cur r10) =
                .ok (bk, cur r12) := hbk0
              simp only [uncurry_apply_pair, MessageP.new_eq, bind_ok]
              apply WP.spec_mono (peek_loop_spec r12 (MessageP.start blk) (MessageP.start_wf blk)
                blk.val.length (by unfold rem; simp [MessageP.start]))
              intro v hv
              rw [hv, bw (wv blk.val.length (cur (MessageP.start blk)))]
              unfold bwv; rw [hpre, run_bind_ok hbk]
              have : bk.size = blk.val.length := by rw [← hbb]; simp
              rw [← this, cur_start, hbb]; rfl

/-! ## `server_hello` -/

/-- The version the first message `msg` chooses: TLS 1.3 unless it is a ServerHello. -/
def decideOf (msg : ByteArray) : inbox.Version :=
  if msg[0]!.toNat = 2 then peekOf (msg.extract 4 msg.size) else .Tls13

/-- `first_message`: the first whole handshake message, if there is one. -/
theorem first_message_spec (hs : Slice Std.U8) :
    inbox.first_message hs ⦃ r => match r with
      | .Ok none => Tls.Spec.IsPartial (bs hs.val) ∧
          (4 ≤ hs.val.length → hs.val.length < 4 + 65535)
      | .Ok (some m) => 4 ≤ m.val.length ∧ m.val.length ≤ hs.val.length ∧
          m.val.length ≤ 4 + 65535 ∧ SessionP.Whole m.val ∧ m.val = hs.val.take m.val.length
      | .Err e => e = .Bound .UnexpectedMessage .HandshakeMessage ∧
          Msgs12P.HeaderTooLong (bs hs.val) ⦄ := by
  unfold inbox.first_message
  apply WP.spec_bind (Msgs12P.message_len_exact hs)
  intro r hr
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    exact hr
  | Ok o =>
    cases o with
    | none =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      exact hr
    | some n =>
      obtain ⟨h4, hn, hn2, hw⟩ := hr
      obtain ⟨t, ht, htv⟩ := Msgs12P.to_get hs n hn
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ht, WP.spec_ok]
      have htl : t.val.length = n.val := by rw [htv, List.length_take]; omega
      rw [htl, htv]
      exact ⟨h4, hn, hn2, hw, rfl⟩

/-- `server_hello`: nothing yet while no message is whole, else the version the first message
chooses; a HelloRetryRequest must end the handshake octets. -/
theorem server_hello_spec (hs : Slice Std.U8) :
    inbox.server_hello hs ⦃ r => match r with
      | .Ok .More => Tls.Spec.IsPartial (bs hs.val) ∧
          (4 ≤ hs.val.length → hs.val.length < 4 + 65535)
      | .Ok (.Decide v) => ∃ n, 4 ≤ n ∧ n ≤ hs.val.length ∧ n ≤ 4 + 65535 ∧
          SessionP.Whole (hs.val.take n) ∧ v = decideOf (bs (hs.val.take n)) ∧
          (v = .Retry → n = hs.val.length)
      | .Err e => (e = .Bound .UnexpectedMessage .HandshakeMessage ∧
            Msgs12P.HeaderTooLong (bs hs.val)) ∨
          (e = .Local .UnexpectedMessage .SplitAcrossKeyChange ∧ ∃ n, 4 ≤ n ∧
            n < hs.val.length ∧ SessionP.Whole (hs.val.take n) ∧
            decideOf (bs (hs.val.take n)) = .Retry) ⦄ := by
  unfold inbox.server_hello
  apply WP.spec_bind (first_message_spec hs)
  intro r hr
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    exact Or.inl hr
  | Ok o =>
    cases o with
    | none =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      exact hr
    | some t =>
      obtain ⟨h4, hn, hn2, hw, htv⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have htl : t.length = t.val.length := rfl
      obtain ⟨x0, xs, hx⟩ : ∃ x xs, t.val = x :: xs := by
        match h' : t.val with
        | [] => rw [h'] at h4; simp at h4
        | x :: xs => exact ⟨x, xs, rfl⟩
      simp only [core.slice.Slice.first, hx, List.head?_cons, core.option.OptionShared0T.copied,
        core.option.Option.unwrap_or_default, bind_ok, Option.map_some]
      have hx0 : t.val[0]! = x0 := by rw [hx]; rfl
      rw [← hx0]
      have h0 : (bs (hs.val.take t.val.length))[0]!.toNat = t.val[0]!.val := by
        rw [← htv, SessionP.bs_get _ _ (by omega)]
      by_cases ht2 : t.val[0]! = messages.handshake_type.SERVER_HELLO
      · have hne : ¬ (t.val[0]! != messages.handshake_type.SERVER_HELLO) = true := by
          simp [ht2]
        rw [if_neg hne]
        obtain ⟨b4, hb4, hb4v⟩ := Msgs12P.from_get t 4#usize (by show 4 ≤ t.val.length; omega)
        simp only [hb4, bind_ok, core.option.Option.unwrap_or_default]
        apply WP.spec_bind (peek_version_spec b4)
        intro v hv
        have hdec : decideOf (bs (hs.val.take t.val.length)) = v := by
          unfold decideOf
          have h2 : messages.handshake_type.SERVER_HELLO.val = 2 := by
            simp [messages.handshake_type.SERVER_HELLO]
          rw [h0, ht2, if_pos h2, hv, hb4v, ← htv, Hello12P.bs_drop]; rfl
        have hlen : (Slice.len t).val = t.val.length := by rw [Slice.len_val]
        have hlh : (Slice.len hs).val = hs.val.length := by rw [Slice.len_val]
        cases v with
        | Retry =>
          by_cases he : Slice.len t = Slice.len hs
          · rw [if_pos he, WP.spec_ok]
            have : t.val.length = hs.val.length := by rw [← hlen, he, hlh]
            exact ⟨t.val.length, h4, hn, hn2, htv ▸ hw, hdec.symm, fun _ => this⟩
          · rw [if_neg he, WP.spec_ok]
            refine Or.inr ⟨rfl, t.val.length, h4, ?_, htv ▸ hw, hdec⟩
            have : t.val.length ≠ hs.val.length := fun e =>
              he (UScalar.eq_of_val_eq (by rw [hlen, hlh, e]))
            omega
        | Tls13 =>
          rw [WP.spec_ok]
          exact ⟨t.val.length, h4, hn, hn2, htv ▸ hw, hdec.symm, fun h => by cases h⟩
        | Tls12 =>
          rw [WP.spec_ok]
          exact ⟨t.val.length, h4, hn, hn2, htv ▸ hw, hdec.symm, fun h => by cases h⟩
      · have hne : (t.val[0]! != messages.handshake_type.SERVER_HELLO) = true :=
          bne_iff_ne.mpr ht2
        rw [if_pos hne, WP.spec_ok]
        refine ⟨t.val.length, h4, hn, hn2, htv ▸ hw, ?_, fun h => by cases h⟩
        have hsv2 : messages.handshake_type.SERVER_HELLO.val = 2 := by
          simp [messages.handshake_type.SERVER_HELLO]
        unfold decideOf
        rw [h0, if_neg]
        intro h2; apply ht2; apply UScalar.eq_of_val_eq; rw [h2, hsv2]

/-! ## Alerts before the ServerHello -/

theorem get1 (s : Slice Std.U8) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s 1#usize =
      ok (s.val[1]?) := by
  simp only [core.slice.Slice.get, core.slice.index.Usize.get]
  rw [Slice.getElem?_Usize_eq]; rfl

/-- `alert_before_hello`: an alert between handshake fragments is `unexpected_message`, one that
isn't two octets `decode_error`; `user_canceled` waits, and every other alert ends the
connection. -/
def AlertOut (interleaved : Bool) (f : List Std.U8)
    (r : core.result.Result inbox.Seen error.Error) : Prop :=
      (interleaved = true → r = .Err (.Local .UnexpectedMessage .UnexpectedRecord)) ∧
      (interleaved = false → f.length ≠ 2 → r = .Err (.Local .DecodeError .Decode)) ∧
      (interleaved = false → f.length = 2 → (f[1]!.val = 90 → r = .Ok .More) ∧
        (f[1]!.val ≠ 90 → ∃ d, r = .Err (.Peer d) ∧
          error.AlertDescription.code d = ok f[1]!))

theorem alert_before_hello_spec (interleaved : Bool) (f : Slice Std.U8) :
    inbox.alert_before_hello interleaved f ⦃ r => AlertOut interleaved f.val r ⦄ := by
  unfold inbox.alert_before_hello
  cases interleaved with
  | true =>
    rw [if_pos rfl, WP.spec_ok]
    unfold AlertOut
    exact ⟨fun _ => rfl, fun h => (by cases h), fun h => by cases h⟩
  | false =>
    rw [if_neg (by decide)]
    simp only [get1, bind_ok]
    have hl : (Slice.len f).val = f.val.length := by rw [Slice.len_val]
    by_cases h2 : f.val.length = 2
    · obtain ⟨a, b, hab⟩ : ∃ a b, f.val = [a, b] := by
        match h' : f.val with
        | [a, b] => exact ⟨a, b, rfl⟩
        | [] => rw [h'] at h2; simp at h2
        | [_] => rw [h'] at h2; simp at h2
        | _ :: _ :: _ :: _ => rw [h'] at h2; simp at h2
      have hb : f.val[1]? = some b := by rw [hab]; rfl
      have hb' : f.val[1]! = b := by rw [hab]; rfl
      rw [hb, hl, h2]
      simp only
      apply WP.spec_bind (SessionP.from_code_spec b)
      rintro d ⟨hc, -, hu⟩
      cases d
      all_goals simp only [WP.spec_ok] <;> unfold AlertOut <;> rw [hb'] <;>
        refine ⟨fun h => (by cases h), fun _ h => absurd h2 h, fun _ _ => ⟨fun h90 => ?_, fun h90 => ?_⟩⟩ <;>
        first
          | rfl
          | exact ⟨_, rfl, hc⟩
          | (exfalso; simp_all [error.AlertDescription.Insts.CoreCmpPartialEqAlertDescription.eq,
              error.AlertDescription.read_discriminant])
    · rw [hl]
      split
      · rename_i heq; exact absurd heq h2
      · simp only [error.Error.decode, bind_ok, WP.spec_ok]
        unfold AlertOut
        exact ⟨fun h => (by cases h), fun _ _ => rfl, fun _ h => absurd h h2⟩

/-! ## `seen` -/

/-- `server_hello_spec`'s post. -/
def ShOut (hs : List Std.U8) (r : core.result.Result inbox.Seen error.Error) : Prop :=
  match r with
  | .Ok .More => Tls.Spec.IsPartial (bs hs) ∧ (4 ≤ hs.length → hs.length < 4 + 65535)
  | .Ok (.Decide v) => ∃ n, 4 ≤ n ∧ n ≤ hs.length ∧ n ≤ 4 + 65535 ∧
      SessionP.Whole (hs.take n) ∧ v = decideOf (bs (hs.take n)) ∧ (v = .Retry → n = hs.length)
  | .Err e => (e = .Bound .UnexpectedMessage .HandshakeMessage ∧ Msgs12P.HeaderTooLong (bs hs)) ∨
      (e = .Local .UnexpectedMessage .SplitAcrossKeyChange ∧ ∃ n, 4 ≤ n ∧ n < hs.length ∧
        SessionP.Whole (hs.take n) ∧ decideOf (bs (hs.take n)) = .Retry)

theorem server_hello_out (hs : Slice Std.U8) :
    inbox.server_hello hs ⦃ r => ShOut hs.val r ⦄ :=
  WP.spec_mono (server_hello_spec hs) (fun r h => by unfold ShOut; exact h)

/-- The record at the end of `rx`: its type and length. -/
def recType (r : List Std.U8) : Nat := r[0]!.val
def recLen (r : List Std.U8) : Nat := r[3]!.val * 256 + r[4]!.val

/-- The types `seen` reads: handshake, change_cipher_spec and alert. -/
def typeOk (t : Nat) : Prop := t = 22 ∨ t = 20 ∨ t = 21

/-- What `seen` does with the record at `at`, `r`. -/
inductive SeenOut (x : inbox.Inbox) (at_ : Nat) :
    core.result.Result inbox.Seen error.Error → inbox.Inbox → Prop where
  | short (h : (x.rx.val.drop at_).length < 5) : SeenOut x at_ (.Ok .More) x
  | other (h5 : 5 ≤ (x.rx.val.drop at_).length)
      (ht : ¬ (typeOk (recType (x.rx.val.drop at_)) ∧ recLen (x.rx.val.drop at_) ≤ 2 ^ 14)) :
      SeenOut x at_ (.Ok (.Decide .Tls13)) x
  | part (h5 : 5 ≤ (x.rx.val.drop at_).length) (ht : typeOk (recType (x.rx.val.drop at_)))
      (hl : recLen (x.rx.val.drop at_) ≤ 2 ^ 14)
      (hp : (x.rx.val.drop at_).length < 5 + recLen (x.rx.val.drop at_)) :
      SeenOut x at_ (.Ok .More) x
  | empty {e : Std.Usize} (h5 : 5 ≤ (x.rx.val.drop at_).length)
      (ht : recType (x.rx.val.drop at_) = 22) (hl : recLen (x.rx.val.drop at_) ≤ 2 ^ 14)
      (hw : 5 + recLen (x.rx.val.drop at_) ≤ (x.rx.val.drop at_).length)
      (hf : (x.rx.val.drop at_).drop 5 = []) (he : e.val = x.empty.val + 1) (hc : e.val ≤ 32) :
      SeenOut x at_ (.Ok .More) { x with empty := e }
  | emptyBound {e : Std.Usize} (h5 : 5 ≤ (x.rx.val.drop at_).length)
      (ht : recType (x.rx.val.drop at_) = 22) (hl : recLen (x.rx.val.drop at_) ≤ 2 ^ 14)
      (hw : 5 + recLen (x.rx.val.drop at_) ≤ (x.rx.val.drop at_).length)
      (hf : (x.rx.val.drop at_).drop 5 = []) (he : e.val = x.empty.val + 1) (hc : 32 < e.val) :
      SeenOut x at_ (.Err (.Bound .UnexpectedMessage .EmptyRecords)) { x with empty := e }
  | alert {res : core.result.Result inbox.Seen error.Error} (h5 : 5 ≤ (x.rx.val.drop at_).length)
      (ht : recType (x.rx.val.drop at_) = 21) (hl : recLen (x.rx.val.drop at_) ≤ 2 ^ 14)
      (hw : 5 + recLen (x.rx.val.drop at_) ≤ (x.rx.val.drop at_).length)
      (ha : AlertOut (decide (x.hs.val ≠ [])) ((x.rx.val.drop at_).drop 5) res) :
      SeenOut x at_ res { x with empty := 0#usize }
  | ccsMore {c : Std.Usize} (h5 : 5 ≤ (x.rx.val.drop at_).length)
      (ht : recType (x.rx.val.drop at_) = 20) (hl : recLen (x.rx.val.drop at_) ≤ 2 ^ 14)
      (hw : 5 + recLen (x.rx.val.drop at_) ≤ (x.rx.val.drop at_).length)
      (hh : x.hs.val = []) (hc : c.val = x.ccs.val + 1)
      (hq : (x.rx.val.drop at_).drop 5 = [1#u8]) (hc2 : c.val ≤ 2) :
      SeenOut x at_ (.Ok .More) { x with ccs := c, empty := 0#usize }
  | ccsDecide {c : Std.Usize} (h5 : 5 ≤ (x.rx.val.drop at_).length)
      (ht : recType (x.rx.val.drop at_) = 20) (hl : recLen (x.rx.val.drop at_) ≤ 2 ^ 14)
      (hw : 5 + recLen (x.rx.val.drop at_) ≤ (x.rx.val.drop at_).length)
      (hh : x.hs.val = []) (hc : c.val = x.ccs.val + 1)
      (hq : ¬ ((x.rx.val.drop at_).drop 5 = [1#u8] ∧ c.val ≤ 2)) :
      SeenOut x at_ (.Ok (.Decide .Tls13)) { x with ccs := c, empty := 0#usize }
  | ccsInterleaved (h5 : 5 ≤ (x.rx.val.drop at_).length)
      (ht : recType (x.rx.val.drop at_) = 20) (hl : recLen (x.rx.val.drop at_) ≤ 2 ^ 14)
      (hw : 5 + recLen (x.rx.val.drop at_) ≤ (x.rx.val.drop at_).length) (hh : x.hs.val ≠ []) :
      SeenOut x at_ (.Err (.Local .UnexpectedMessage .ChangeCipherSpec)) { x with empty := 0#usize }
  | hsBound (h5 : 5 ≤ (x.rx.val.drop at_).length)
      (ht : recType (x.rx.val.drop at_) = 22) (hl : recLen (x.rx.val.drop at_) ≤ 2 ^ 14)
      (hw : 5 + recLen (x.rx.val.drop at_) ≤ (x.rx.val.drop at_).length)
      (hf : (x.rx.val.drop at_).drop 5 ≠ [])
      (hb : 65535 + 4 < x.hs.val.length + ((x.rx.val.drop at_).drop 5).length) :
      SeenOut x at_ (.Ok (.Decide .Tls13)) { x with empty := 0#usize }
  | hello {res : core.result.Result inbox.Seen error.Error} {hs' : alloc.vec.Vec Std.U8}
      (h5 : 5 ≤ (x.rx.val.drop at_).length)
      (ht : recType (x.rx.val.drop at_) = 22) (hl : recLen (x.rx.val.drop at_) ≤ 2 ^ 14)
      (hw : 5 + recLen (x.rx.val.drop at_) ≤ (x.rx.val.drop at_).length)
      (hf : (x.rx.val.drop at_).drop 5 ≠ [])
      (hb : x.hs.val.length + ((x.rx.val.drop at_).drop 5).length ≤ 65535 + 4)
      (hv : hs'.val = x.hs.val ++ (x.rx.val.drop at_).drop 5) (hr : ShOut hs'.val res) :
      SeenOut x at_ res { x with hs := hs', empty := 0#usize }

theorem seen_spec (x : inbox.Inbox) (at_ : Std.Usize) (hat : at_.val ≤ x.rx.val.length)
    (he : x.empty.val ≤ 32) (hc : x.ccs.val ≤ 2) (hh : x.hs.val.length ≤ 65539)
    (hrx : x.rx.val.length ≤ 2 ^ 20) :
    inbox.Inbox.seen x at_ ⦃ p => SeenOut x at_.val p.1 p.2 ⦄ := by
  unfold inbox.Inbox.seen
  have hd : (alloc.vec.Vec.deref x.rx).val = x.rx.val := SessionP.deref_val _
  obtain ⟨rec, hrec, hrv⟩ := Msgs12P.from_get (alloc.vec.Vec.deref x.rx) at_ (by rw [hd]; exact hat)
  rw [hd] at hrv
  simp only [hrec, bind_ok, core.option.Option.unwrap_or_default]
  have hrl : (Slice.len rec).val = (x.rx.val.drop at_.val).length := by
    rw [Slice.len_val, ← hrv]
  have h5v : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  by_cases h5 : Slice.len rec < record.HEADER_LEN
  · rw [if_pos h5, WP.spec_ok]
    exact .short (by have : (Slice.len rec).val < record.HEADER_LEN.val := h5; omega)
  rw [if_neg h5]
  have h5' : 5 ≤ (x.rx.val.drop at_.val).length := by
    have : ¬ (Slice.len rec).val < record.HEADER_LEN.val := h5; omega
  step with ProtectP.header_read_spec rec (by rw [Slice.length, hrv]; omega) as ⟨hd, hct, _hver, hlen⟩
  simp only [lift, bind_ok, record.ContentType.code]
  have hL := core.convert.num.FromUsizeU16.from_val_eq hd.len
  generalize core.convert.num.FromUsizeU16.from hd.len = L at hL ⊢
  have hrt : recType (x.rx.val.drop at_.val) = hd.content_type.val := by rw [recType, ← hrv, hct]
  have hrlL : recLen (x.rx.val.drop at_.val) = L.val := by rw [recLen, ← hrv, hL, hlen]
  have n1 : ¬ (22#u8 = 20#u8) := by decide
  have n2 : ¬ (22#u8 = 21#u8) := by decide
  have n3 : ¬ (20#u8 = 21#u8) := by decide
  have n4 : ¬ (20#u8 = 22#u8) := by decide
  have n5 : ¬ (21#u8 = 22#u8) := by decide
  have n6 : ¬ (21#u8 = 20#u8) := by decide
  have hmE : connection.MAX_EMPTY_RECORDS.val = 32 := by simp [connection.MAX_EMPTY_RECORDS]
  have hmC : connection.MAX_CHANGE_CIPHER_SPEC.val = 2 := by simp [connection.MAX_CHANGE_CIPHER_SPEC]
  have hmH : messages.MAX_HANDSHAKE_MESSAGE.val = 65535 := by simp [messages.MAX_HANDSHAKE_MESSAGE]
  have arr : ∀ (t : Slice Std.U8) (a : Std.Array Std.U8 1#usize),
      Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 t a =
        ok (decide (t.val = a.val)) := by
    intro t a; simp only [Shared0Slice.Insts.CoreCmpPartialEqArray.eq]; exact MachineP.pairwiseEq_u8 _ _
  by_cases t22 : hd.content_type = 22#u8
  · simp only [t22, n1, n2, ↓reduceIte]
    have ht : recType (x.rx.val.drop at_.val) = 22 := by rw [hrt, t22]; rfl
    step with RecordP.max_plaintext_spec as ⟨mp, hmp⟩
    split
    · rename_i hgt; rw [WP.spec_ok]
      have : mp.val < L.val := hgt
      exact .other h5' (fun ⟨_, h⟩ => by omega)
    rename_i hle
    have hl : recLen (x.rx.val.drop at_.val) ≤ 2 ^ 14 := by
      have : ¬ mp.val < L.val := hle; omega
    step as ⟨i6, hi6⟩
    split
    · rename_i hp; rw [WP.spec_ok]
      have : (Slice.len rec).val < i6.val := hp
      exact .part h5' (Or.inl ht) hl (by rw [h5v] at hi6; omega)
    rename_i hnp
    have hw : 5 + recLen (x.rx.val.drop at_.val) ≤ (x.rx.val.drop at_.val).length := by
      have : ¬ (Slice.len rec).val < i6.val := hnp; rw [h5v] at hi6; omega
    obtain ⟨frag, hfr, hfv⟩ := Msgs12P.from_get rec record.HEADER_LEN (by rw [h5v, hrv]; omega)
    have hfv' : frag.val = (x.rx.val.drop at_.val).drop 5 := by rw [hfv, hrv, h5v]
    simp only [hfr, bind_ok, EncodeP.is_empty_ok, decide_eq_true_eq]
    split
    · rename_i he0
      rw [hfv'] at he0
      step as ⟨e, hev⟩
      split
      · rename_i hgt; rw [WP.spec_ok]
        exact .emptyBound h5' ht hl hw he0 hev (by have : connection.MAX_EMPTY_RECORDS.val < e.val := hgt; omega)
      · rename_i hle; rw [WP.spec_ok]
        exact .empty h5' ht hl hw he0 hev (by have : ¬ connection.MAX_EMPTY_RECORDS.val < e.val := hle; omega)
    · rename_i hne
      rw [hfv'] at hne
      have hfl : (Slice.len frag).val = ((x.rx.val.drop at_.val).drop 5).length := by
        rw [Slice.len_val]; show frag.val.length = _; rw [hfv']
      have hfl2 : ((x.rx.val.drop at_.val).drop 5).length ≤ 2 ^ 20 := by simp; omega
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      rw [hmH] at hi10
      rw [alloc.vec.Vec.len_val, hfl] at hi9
      have hhl : x.hs.length = x.hs.val.length := rfl
      split
      · rename_i hgt; rw [WP.spec_ok]
        have : i10.val < i9.val := hgt
        exact .hsBound h5' ht hl hw hne (by omega)
      · rename_i hle
        have : ¬ i10.val < i9.val := hle
        step with SessionP.extend_max x.hs frag (by scalar_tac) as ⟨v, hv⟩
        apply WP.spec_bind (server_hello_out (alloc.vec.Vec.deref v))
        intro r hr
        rw [WP.spec_ok]
        rw [SessionP.deref_val] at hr
        exact .hello h5' ht hl hw hne (by omega) (by rw [hv, hfv']) hr
  by_cases t21 : hd.content_type = 21#u8
  · simp only [t22, t21, n1, n2, n3, n5, n6, ↓reduceIte]
    have ht : recType (x.rx.val.drop at_.val) = 21 := by rw [hrt, t21]; rfl
    step with RecordP.max_plaintext_spec as ⟨mp, hmp⟩
    split
    · rename_i hgt; rw [WP.spec_ok]
      have : mp.val < L.val := hgt
      exact .other h5' (fun ⟨_, h⟩ => by omega)
    rename_i hle
    have hl : recLen (x.rx.val.drop at_.val) ≤ 2 ^ 14 := by
      have : ¬ mp.val < L.val := hle; omega
    step as ⟨i6, hi6⟩
    split
    · rename_i hp; rw [WP.spec_ok]
      have : (Slice.len rec).val < i6.val := hp
      exact .part h5' (Or.inr (Or.inr ht)) hl (by rw [h5v] at hi6; omega)
    rename_i hnp
    have hw : 5 + recLen (x.rx.val.drop at_.val) ≤ (x.rx.val.drop at_.val).length := by
      have : ¬ (Slice.len rec).val < i6.val := hnp; rw [h5v] at hi6; omega
    obtain ⟨frag, hfr, hfv⟩ := Msgs12P.from_get rec record.HEADER_LEN (by rw [h5v, hrv]; omega)
    have hfv' : frag.val = (x.rx.val.drop at_.val).drop 5 := by rw [hfv, hrv, h5v]
    simp only [hfr, bind_ok, EncodeP.is_empty_ok, decide_eq_true_eq]
    step with SessionP.vec_empty x.hs as ⟨b1, hb1⟩
    apply WP.spec_bind (alert_before_hello_spec _ frag)
    intro r hr
    rw [WP.spec_ok]
    have hi : decide (¬ b1 = true) = decide (x.hs.val ≠ []) := by simp [hb1]
    rw [hi, hfv'] at hr
    exact .alert h5' ht hl hw hr
  by_cases t20 : hd.content_type = 20#u8
  · simp only [t22, t20, n1, n2, n3, n4, n6, ↓reduceIte]
    have ht : recType (x.rx.val.drop at_.val) = 20 := by rw [hrt, t20]; rfl
    step with RecordP.max_plaintext_spec as ⟨mp, hmp⟩
    split
    · rename_i hgt; rw [WP.spec_ok]
      have : mp.val < L.val := hgt
      exact .other h5' (fun ⟨_, h⟩ => by omega)
    rename_i hle
    have hl : recLen (x.rx.val.drop at_.val) ≤ 2 ^ 14 := by
      have : ¬ mp.val < L.val := hle; omega
    step as ⟨i6, hi6⟩
    split
    · rename_i hp; rw [WP.spec_ok]
      have : (Slice.len rec).val < i6.val := hp
      exact .part h5' (Or.inr (Or.inl ht)) hl (by rw [h5v] at hi6; omega)
    rename_i hnp
    have hw : 5 + recLen (x.rx.val.drop at_.val) ≤ (x.rx.val.drop at_.val).length := by
      have : ¬ (Slice.len rec).val < i6.val := hnp; rw [h5v] at hi6; omega
    obtain ⟨frag, hfr, hfv⟩ := Msgs12P.from_get rec record.HEADER_LEN (by rw [h5v, hrv]; omega)
    have hfv' : frag.val = (x.rx.val.drop at_.val).drop 5 := by rw [hfv, hrv, h5v]
    simp only [hfr, bind_ok, EncodeP.is_empty_ok, decide_eq_true_eq]
    step with SessionP.vec_empty x.hs as ⟨b1, hb1⟩
    split
    · rename_i hb
      have hh0 := hb1.mp hb
      step as ⟨c, hcv⟩
      simp only [arr, bind_ok]
      have ha : (Std.Array.make 1#usize [1#u8] inbox.Inbox.seen._proof_1).val = [1#u8] := rfl
      rw [ha, hfv']
      by_cases hq : (x.rx.val.drop at_.val).drop 5 = [1#u8]
      · simp only [hq, decide_true, ↓reduceIte, bind_ok]
        by_cases hc2 : c.val ≤ 2
        · have : (c ≤ connection.MAX_CHANGE_CIPHER_SPEC) := by
            show c.val ≤ connection.MAX_CHANGE_CIPHER_SPEC.val; omega
          simp only [this, decide_true, ↓reduceIte, WP.spec_ok]
          exact .ccsMore h5' ht hl hw hh0 hcv hq hc2
        · have : ¬ (c ≤ connection.MAX_CHANGE_CIPHER_SPEC) := by
            show ¬ c.val ≤ connection.MAX_CHANGE_CIPHER_SPEC.val; omega
          simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact .ccsDecide h5' ht hl hw hh0 hcv (fun ⟨_, h⟩ => hc2 h)
      · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
        exact .ccsDecide h5' ht hl hw hh0 hcv (fun ⟨h, _⟩ => hq h)
    · rename_i hb
      have hh0 : x.hs.val ≠ [] := fun h => hb (hb1.mpr h)
      rw [WP.spec_ok]
      exact .ccsInterleaved h5' ht hl hw hh0
  · simp only [t22, t20, t21, ↓reduceIte, WP.spec_ok]
    refine .other h5' (fun ⟨h, _⟩ => ?_)
    rw [hrt] at h
    rcases h with h | h | h
    · exact t22 (UScalar.eq_of_val_eq (by simpa using h))
    · exact t20 (UScalar.eq_of_val_eq (by simpa using h))
    · exact t21 (UScalar.eq_of_val_eq (by simpa using h))

/-! ## The 1.3 client before the ServerHello -/

section Pre

open Tls.Spec

variable {Pk : Type} (cfg : ClientConfig Pk) (h : Hello)

/-- The 1.3 client in `WAIT_SH` with the handshake octets `hs`. -/
def preConn (seq : Nat) (hs : List Std.U8) : Connection :=
  ⟨.waitSh h, seq, bs hs, ByteArray.empty, false⟩

/-- The server's whole records `W` leave the 1.3 client in `WAIT_SH` with the octets `hs` of a
message that isn't whole. -/
def Pre (W hs : List Std.U8) : Prop :=
  IsPartial (bs hs) ∧ ∃ seq, Run cfg h (bs W) (preConn h seq hs)

/-- A whole record: a header and the fragment that its length names. -/
def WholeRec (r : List Std.U8) : Prop := 5 ≤ r.length ∧ recLen r = r.length - 5

theorem pre_start : Pre cfg h [] [] :=
  ⟨Or.inl (by simp), 0, by simpa [preConn] using (Run.start : Run cfg h ByteArray.empty _)⟩

theorem open_pre (seq : Nat) (hs : List Std.U8) (r : Record) :
    (preConn h seq hs).openRecord r = (checkPlaintextRecord r).map (·, r.fragment) := by
  simp [Connection.openRecord, preConn, Session.serverSecret]

theorem rec_type (r : List Std.U8) : (ProtectP.recordOf r).type = recType r := rfl

theorem rec_frag_size {r : List Std.U8} (hr : WholeRec r) :
    (ProtectP.recordOf r).fragment.size = recLen r := by
  show (bs (r.drop 5)).size = _
  rw [bs_size, List.length_drop, hr.2]

theorem rec_bytes {W r : List Std.U8} (hr : WholeRec r) :
    bs W ++ encodeRecord (ProtectP.recordOf r).type (ProtectP.recordOf r).version
      (ProtectP.recordOf r).fragment = bs (W ++ r) := by
  rw [SessionP.record_octets r hr.1 hr.2, bs_append]

theorem check_code (r : Record) (t : ContentType) (ht : r.type = t.code) (hi : t ≠ .invalid)
    (hs : r.fragment.size ≤ 2 ^ 14) : checkPlaintextRecord r = .ok t := by
  have : ¬ r.fragment.size > maxPlaintextLength := by unfold maxPlaintextLength; omega
  unfold checkPlaintextRecord
  rw [if_neg this, ht]
  cases t <;> simp_all [ContentType.ofCode?, ContentType.code, List.find?] <;> rfl

theorem pre_handshake {W hs r : List Std.U8} (hp : Pre cfg h W hs) (hr : WholeRec r)
    (ht : recType r = 22) (hl : recLen r ≤ 2 ^ 14) (hq : IsPartial (bs (hs ++ r.drop 5))) :
    Pre cfg h (W ++ r) (hs ++ r.drop 5) := by
  obtain ⟨-, seq, hrun⟩ := hp
  refine ⟨hq, seq + 1, ?_⟩
  have hc := check_code (ProtectP.recordOf r) .handshake (by rw [rec_type, ht]; rfl) (by decide)
    (by rw [rec_frag_size hr]; exact hl)
  have := Run.record (r := ProtectP.recordOf r) hrun rfl
    (Receives.handshake (by rw [rec_type, ht]; decide)
      (by rw [open_pre, hc]; rfl) (Reads.refl _) (by simpa [preConn, ProtectP.recordOf, bs_append] using hq))
  rw [rec_bytes hr] at this
  simpa [preConn, ProtectP.recordOf, bs_append] using this

theorem pre_cancel {W r : List Std.U8} (hp : Pre cfg h W []) (hr : WholeRec r)
    (ht : recType r = 21) (hl : recLen r ≤ 2 ^ 14) (h2 : (r.drop 5).length = 2)
    (h90 : (r.drop 5)[1]!.val = 90) : Pre cfg h (W ++ r) [] := by
  obtain ⟨hq, seq, hrun⟩ := hp
  refine ⟨hq, seq + 1, ?_⟩
  have hc := check_code (ProtectP.recordOf r) .alert (by rw [rec_type, ht]; rfl) (by decide)
    (by rw [rec_frag_size hr]; exact hl)
  have := Run.record (r := ProtectP.recordOf r) hrun rfl
    (Receives.userCanceled (x := (ProtectP.recordOf r).fragment) (by rw [rec_type, ht]; decide)
      (by rw [open_pre, hc]; rfl) rfl (by simp [ProtectP.recordOf, h2])
      (by rw [show (ProtectP.recordOf r).fragment = bs (r.drop 5) from rfl,
        SessionP.bs_get _ _ (by omega), h90]; rfl))
  rw [rec_bytes hr] at this
  simpa [preConn] using this

theorem pre_ccs {W r : List Std.U8} (hp : Pre cfg h W []) (hr : WholeRec r)
    (ht : recType r = 20) (h1 : r.drop 5 = [1#u8]) : Pre cfg h (W ++ r) [] := by
  obtain ⟨hq, seq, hrun⟩ := hp
  refine ⟨hq, seq, ?_⟩
  have := Run.record (r := ProtectP.recordOf r) hrun rfl
    (Receives.changeCipherSpec (by rw [rec_type, ht]; rfl)
      (by
        unfold acceptChangeCipherSpec
        rw [if_pos ⟨by rw [rec_type, ht]; rfl, by simp [preConn, Session.handshaking],
          by rw [show (ProtectP.recordOf r).fragment = bs (r.drop 5) from rfl, h1]; decide +kernel⟩]; rfl)
      rfl)
  rw [rec_bytes hr] at this
  exact this

theorem bs_ne {l : List Std.U8} (h : l ≠ []) : bs l ≠ ByteArray.empty := by
  intro he
  apply h
  have := congrArg ByteArray.size he
  rw [bs_size] at this
  exact List.eq_nil_of_length_eq_zero this

theorem alert_open {seq : Nat} {hs r : List Std.U8} (hr : WholeRec r) (ht : recType r = 21)
    (hl : recLen r ≤ 2 ^ 14) :
    (preConn h seq hs).openRecord (ProtectP.recordOf r) = .ok (.alert, bs (r.drop 5)) := by
  rw [open_pre, check_code _ .alert (by rw [rec_type, ht]; rfl) (by decide)
    (by rw [rec_frag_size hr]; exact hl)]; rfl

theorem ne_ccs {r : List Std.U8} (ht : recType r = 21 ∨ recType r = 22) :
    (ProtectP.recordOf r).type ≠ ContentType.changeCipherSpec.code := by
  rw [rec_type]; rcases ht with h | h <;> rw [h] <;> decide

/-- Section 5.1: an alert between the fragments of a handshake message. -/
theorem rej_alert_interleaved {W hs r : List Std.U8} (hp : Pre cfg h W hs) (hr : WholeRec r)
    (ht : recType r = 21) (hl : recLen r ≤ 2 ^ 14) (hne : hs ≠ []) :
    Rejects cfg h (bs (W ++ r)) (.waitSh h) .unexpectedMessage := by
  obtain ⟨-, seq, hrun⟩ := hp
  have := Rejects.record (r := ProtectP.recordOf r) hrun rfl
    (Refuses.interleaved (ne_ccs (Or.inl ht)) (alert_open h hr ht hl) (Or.inl rfl) (bs_ne hne))
  rwa [rec_bytes hr] at this

/-- Section 6: an alert that isn't two octets. -/
theorem rej_alert_size {W hs r : List Std.U8} (hp : Pre cfg h W hs) (hr : WholeRec r)
    (ht : recType r = 21) (hl : recLen r ≤ 2 ^ 14) (h2 : (r.drop 5).length ≠ 2) :
    Rejects cfg h (bs (W ++ r)) (.waitSh h) .decodeError := by
  obtain ⟨-, seq, hrun⟩ := hp
  have := Rejects.record (r := ProtectP.recordOf r) hrun rfl
    (Refuses.alert (ne_ccs (Or.inl ht)) (alert_open h hr ht hl) (by rw [bs_size]; exact h2))
  rwa [rec_bytes hr] at this

/-- Section 6: every other alert ends the connection. -/
theorem ends_alert {W r : List Std.U8} (hp : Pre cfg h W []) (hr : WholeRec r)
    (ht : recType r = 21) (hl : recLen r ≤ 2 ^ 14) (h2 : (r.drop 5).length = 2)
    (hd : (r.drop 5)[1]!.val ≠ 90) :
    Ends cfg h (bs (W ++ r)) (r.drop 5)[1]!.val := by
  obtain ⟨-, seq, hrun⟩ := hp
  have hx : (bs (r.drop 5))[1]!.toNat = (r.drop 5)[1]!.val := SessionP.bs_get _ _ (by omega)
  have := Ends.record (r := ProtectP.recordOf r) hrun rfl
    (Ended.alert (ne_ccs (Or.inl ht)) (alert_open h hr ht hl) rfl (by rw [bs_size]; exact h2)
      (by rw [hx]; exact hd) (fun _ => rfl))
  rwa [rec_bytes hr, hx] at this

/-- Section 5.1: a `change_cipher_spec` between the fragments of a handshake message. -/
theorem rej_ccs_interleaved {W hs r : List Std.U8} (hp : Pre cfg h W hs) (hr : WholeRec r)
    (ht : recType r = 20) (hne : hs ≠ []) :
    Rejects cfg h (bs (W ++ r)) (.waitSh h) .unexpectedMessage := by
  obtain ⟨-, seq, hrun⟩ := hp
  have := Rejects.record (r := ProtectP.recordOf r) hrun rfl
    (Refuses.interleavedChange (by rw [rec_type, ht]; rfl) (bs_ne hne))
  rwa [rec_bytes hr] at this

/-- Section 5.1: a HelloRetryRequest, a key change, that its record doesn't end. -/
theorem rej_split {W hs r : List Std.U8} (hp : Pre cfg h W hs) (hr : WholeRec r)
    (ht : recType r = 22) (hl : recLen r ≤ 2 ^ 14) {n : Nat} (hn : n < (hs ++ r.drop 5).length)
    (hw : SessionP.Whole ((hs ++ r.drop 5).take n))
    (h2 : ((hs ++ r.drop 5).take n)[0]!.val = 2) :
    Rejects cfg h (bs (W ++ r)) (.waitSh h) .unexpectedMessage := by
  obtain ⟨-, seq, hrun⟩ := hp
  have hc := check_code (ProtectP.recordOf r) .handshake (by rw [rec_type, ht]; rfl) (by decide)
    (by rw [rec_frag_size hr]; exact hl)
  have h4 := hw.header
  have := Rejects.record (r := ProtectP.recordOf r) hrun rfl
    (Refuses.boundary (x := bs (r.drop 5)) (msg := bs ((hs ++ r.drop 5).take n))
      (rest := bs ((hs ++ r.drop 5).drop n)) (ne_ccs (Or.inr ht))
      (by rw [open_pre, hc]; rfl) (Reads.refl _)
      (by simp only [preConn]; rw [← bs_append, ← bs_append, List.take_append_drop])
      (SessionP.is_message hw)
      (by
        unfold endsRecord
        rw [SessionP.bs_get ((hs ++ r.drop 5).take n) 0 (by omega), h2]; decide)
      (bs_ne (by
        intro he
        have := congrArg List.length he
        rw [List.length_drop, List.length_nil] at this; omega)))
  rwa [rec_bytes hr] at this

end Pre

/-! ## Records in `rx` -/

/-- Whole records, one after another. -/
inductive Recs : List Std.U8 → Prop where
  | nil : Recs []
  | cons {r W : List Std.U8} (hr : WholeRec r) (hW : Recs W) : Recs (r ++ W)

theorem Recs.snoc {W r : List Std.U8} (hW : Recs W) (hr : WholeRec r) : Recs (W ++ r) := by
  induction hW with
  | nil => simpa using Recs.cons hr Recs.nil
  | cons hr' _ ih => rw [List.append_assoc]; exact Recs.cons hr' ih

/-- The start of a record that isn't all there. -/
def PartLen (P : List Std.U8) : Prop := P.length < 5 ∨ P.length < 5 + recLen P

theorem get_app {r t : List Std.U8} {i : Nat} (h : i < r.length) : (r ++ t)[i]! = r[i]! := by
  rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left h, getElem!_pos r i h]

theorem recLen_app {r t : List Std.U8} (h : 5 ≤ r.length) : recLen (r ++ t) = recLen r := by
  unfold recLen; rw [get_app (by omega), get_app (by omega)]

theorem recType_app {r t : List Std.U8} (h : 5 ≤ r.length) : recType (r ++ t) = recType r := by
  unfold recType; rw [get_app (by omega)]

theorem whole_len {r : List Std.U8} (h : WholeRec r) : r.length = 5 + recLen r := by
  have := h.2; have := h.1; omega

theorem header_len_val : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]

theorem header_rec (s : Slice Std.U8) (h5 : 5 ≤ s.val.length) :
    record.Header.read s ⦃ hd => hd.content_type.val = recType s.val ∧
      (core.convert.num.FromUsizeU16.from hd.len).val = recLen s.val ⦄ := by
  apply WP.spec_mono (ProtectP.header_read_spec s h5)
  rintro hd ⟨h1, -, h3⟩
  refine ⟨by rw [h1]; rfl, ?_⟩
  rw [core.convert.num.FromUsizeU16.from_val_eq, h3]; rfl

theorem record_start_spec (rx : Slice Std.U8) {W P : List Std.U8} (hrx : rx.val = W ++ P)
    (hW : Recs W) (hP : PartLen P) (hb : rx.val.length ≤ 2 ^ 20) :
    inbox.record_start rx ⦃ a => a.val = W.length ⦄ := by
  unfold inbox.record_start inbox.record_start_loop
  have hlen : (Slice.len rx).val = W.length + P.length := by rw [Slice.len_val]; simp [Slice.length, hrx]
  apply loop.spec_decr_nat (fun a : Std.Usize => rx.val.length - a.val)
    (fun a => ∃ W1 W2, W = W1 ++ W2 ∧ a.val = W1.length ∧ Recs W2)
  · rintro a ⟨W1, W2, hW12, ha, hW2⟩
    unfold inbox.record_start_loop.body
    have hal : a.val ≤ (Slice.len rx).val := by rw [hlen, ha, hW12]; simp; omega
    have hdrop : rx.val.drop a.val = W2 ++ P := by rw [hrx, hW12, ha]; simp
    have hrxl : rx.val.length = W.length + P.length := by simp [hrx]
    have ha2 : a.val ≤ 2 ^ 20 := by rw [hlen, ← hrxl] at hal; omega
    rcases hW2 with _ | ⟨hr, hW3⟩
    · -- no whole record left
      step as ⟨i1, hi1⟩
      by_cases hge : i1 ≥ record.HEADER_LEN
      · rw [if_pos hge]
        have hge' : 5 ≤ i1.val := by have : record.HEADER_LEN.val ≤ i1.val := hge; rwa [header_len_val] at this
        obtain ⟨t, ht, htv⟩ := Msgs12P.from_get rx a (by omega)
        rw [hdrop] at htv
        simp only [List.nil_append] at htv
        simp only [ht, bind_ok, core.option.Option.unwrap_or_default]
        have ht5 : 5 ≤ t.val.length := by rw [htv]; rw [hi1, hlen, ha, hW12] at hge'; simp at hge'; omega
        have hpl : P.length < 5 + recLen P := by
          rcases hP with h | h
          · rw [htv] at ht5; omega
          · exact h
        step with header_rec t ht5 as ⟨hd, _hct, hL⟩
        simp only [lift, bind_ok]
        have hLb : (core.convert.num.FromUsizeU16.from hd.len).val < 65536 := by
          rw [core.convert.num.FromUsizeU16.from_val_eq]; scalar_tac
        generalize core.convert.num.FromUsizeU16.from hd.len = L at hL hLb ⊢
        rw [htv] at hL
        step as ⟨j2, hj2⟩
        step as ⟨j3, hj3⟩
        rw [header_len_val] at hj2
        have : j3 > Slice.len rx := by
          show (Slice.len rx).val < j3.val
          rw [hj3, hj2, hL, hlen, ha, hW12]; simp; omega
        rw [if_pos this, WP.spec_ok]
        simp [ha, hW12]
      · rw [if_neg hge, WP.spec_ok]; simp [ha, hW12]
    · rename_i r W3
      have h5 := hr.1
      have hrl := whole_len hr
      step as ⟨i1, hi1⟩
      have hge : i1 ≥ record.HEADER_LEN := by
        show record.HEADER_LEN.val ≤ i1.val
        rw [header_len_val, hi1, hlen, ha, hW12]; simp; omega
      rw [if_pos hge]
      obtain ⟨t, ht, htv⟩ := Msgs12P.from_get rx a (by omega)
      rw [hdrop] at htv
      simp only [ht, bind_ok, core.option.Option.unwrap_or_default]
      have ht5 : 5 ≤ t.val.length := by rw [htv]; simp; omega
      step with header_rec t ht5 as ⟨hd, _hct, hL⟩
      simp only [lift, bind_ok]
      have hLb : (core.convert.num.FromUsizeU16.from hd.len).val < 65536 := by
        rw [core.convert.num.FromUsizeU16.from_val_eq]; scalar_tac
      generalize core.convert.num.FromUsizeU16.from hd.len = L at hL hLb ⊢
      rw [htv, List.append_assoc, recLen_app h5] at hL
      step as ⟨j2, hj2⟩
      step as ⟨j3, hj3⟩
      rw [header_len_val] at hj2
      have : ¬ j3 > Slice.len rx := by
        show ¬ (Slice.len rx).val < j3.val
        rw [hj3, hj2, hL, hlen, ha, hW12]; simp; omega
      rw [if_neg this]
      step as ⟨i5, hi5⟩
      step as ⟨at1, hat1⟩
      refine ⟨⟨W1 ++ r, W3, by rw [hW12, List.append_assoc], ?_, hW3⟩, ?_⟩
      · rw [hat1, hi5, header_len_val, hL, ha]; simp; omega
      · rw [hat1, hi5, header_len_val, hL, ha, hrxl, hW12]; simp; omega
  · exact ⟨[], W, rfl, rfl, hW⟩

theorem record_wanted_spec (rx : Slice Std.U8) (hp : 5 ≤ rx.val.length → rx.val.length ≤ 5 + recLen rx.val) :
    inbox.record_wanted rx ⦃ w => w.val = if rx.val.length < 5 then 5 - rx.val.length
      else 5 + recLen rx.val - rx.val.length ⦄ := by
  unfold inbox.record_wanted
  have hl : (Slice.len rx).val = rx.val.length := by rw [Slice.len_val]
  by_cases h : Slice.len rx < record.HEADER_LEN
  · have h' : rx.val.length < 5 := by
      have : (Slice.len rx).val < record.HEADER_LEN.val := h; rwa [hl, header_len_val] at this
    rw [if_pos h]
    step as ⟨w, hw⟩
    rw [hw, hl, header_len_val, if_pos h']
  · have h' : 5 ≤ rx.val.length := by
      have : ¬ (Slice.len rx).val < record.HEADER_LEN.val := h; rw [hl, header_len_val] at this; omega
    rw [if_neg h]
    step with header_rec rx h' as ⟨hd, _hct, hL⟩
    simp only [lift, bind_ok]
    have hLb : (core.convert.num.FromUsizeU16.from hd.len).val < 65536 := by
      rw [core.convert.num.FromUsizeU16.from_val_eq]; scalar_tac
    generalize core.convert.num.FromUsizeU16.from hd.len = L at hL hLb ⊢
    step as ⟨i2, hi2⟩
    step as ⟨w, hw⟩
    · rw [hi2, hl, header_len_val, hL]; exact hp h'
    rw [hw, hi2, hl, header_len_val, hL, if_neg (by omega)]

theorem max_hello_input : inbox.MAX_HELLO_INPUT ⦃ m => m.val = 66580 ⦄ := by
  unfold inbox.MAX_HELLO_INPUT record.MAX_RECORD record.MAX_CIPHERTEXT
  have e : (1#usize <<< 14#i32 : Result Std.Usize) = record.MAX_PLAINTEXT := by unfold record.MAX_PLAINTEXT; rfl
  rw [e]
  step with RecordP.max_plaintext_spec as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  · rw [hb, ha, header_len_val]; scalar_tac
  step as ⟨d, hd⟩
  · rw [hc, hb, ha, header_len_val]; scalar_tac
  rw [hd, hc, hb, ha, header_len_val]; rfl

/-! ## `take` -/

section Take

open Tls.Spec

variable {Pk : Type} (cfg : ClientConfig Pk) (h : Hello)

/-- Records `W` that are all before the ServerHello, and the handshake octets `hs` among them. -/
inductive Plain : List Std.U8 → List Std.U8 → Prop where
  | nil : Plain [] []
  | snoc {W hs r : List Std.U8} (hW : Plain W hs) (hr : WholeRec r) (ht : typeOk (recType r))
      (hl : recLen r ≤ 2 ^ 14) :
      Plain (W ++ r) (hs ++ if recType r = 22 then r.drop 5 else [])

theorem Plain.recs {W hs : List Std.U8} (h : Plain W hs) : Recs W := by
  induction h with
  | nil => exact .nil
  | snoc _ hr _ _ ih => exact ih.snoc hr

/-- `W` ends with `k` empty handshake records in a row. -/
inductive EmptyTail : List Std.U8 → Nat → Prop where
  | zero (W : List Std.U8) : EmptyTail W 0
  | succ {W r : List Std.U8} {k : Nat} (hW : EmptyTail W k) (hr : WholeRec r) (ht : recType r = 22)
      (hf : r.drop 5 = []) : EmptyTail (W ++ r) (k + 1)

/-- The whole records `W` hold `k` change_cipher_spec records. -/
inductive CcsCount : List Std.U8 → Nat → Prop where
  | nil : CcsCount [] 0
  | snoc {W r : List Std.U8} {k : Nat} (hW : CcsCount W k) (hr : WholeRec r) :
      CcsCount (W ++ r) (if recType r = 20 then k + 1 else k)

theorem CcsCount.nil_eq {k : Nat} (h : CcsCount [] k) : k = 0 := by
  have key : ∀ l k, CcsCount l k → l = [] → k = 0 := by
    intro l k h hl
    cases h with
    | nil => rfl
    | snoc hW hr =>
      exfalso
      have h5 := hr.1
      have := congrArg List.length hl
      simp only [List.length_append, List.length_nil] at this
      omega
  exact key _ _ h rfl

/-- The inbox before the choice: whole records up to `at_`, then the start of one. -/
structure Undecided (x : inbox.Inbox) (at_ : Nat) : Prop where
  le : at_ ≤ x.rx.val.length
  plain : Plain (x.rx.val.take at_) x.hs.val
  pre : Pre cfg h (x.rx.val.take at_) x.hs.val
  part : PartLen (x.rx.val.drop at_)
  ccs : x.ccs.val ≤ 2
  empty : x.empty.val ≤ 32
  tail : EmptyTail (x.rx.val.take at_) x.empty.val
  hs : x.hs.val.length ≤ 65539
  rx : x.rx.val.length ≤ 66580
  ccsIn : CcsCount (x.rx.val.take at_) x.ccs.val

/-- Why the inbox chose: `rx` is whole records `W` that leave the 1.3 client in `WAIT_SH` with the
handshake octets `hs0`, then a record `r`. -/
inductive DecideWhy (W hs0 r : List Std.U8) (x : inbox.Inbox) : inbox.Version → Prop where
  /-- The handshake octets start with a whole message. -/
  | peek {k : Nat} (hr : WholeRec r) (ht : recType r = 22) (hl : recLen r ≤ 2 ^ 14)
      (hh : x.hs.val = hs0 ++ r.drop 5) (hk4 : 4 ≤ k) (hk : k ≤ x.hs.val.length)
      (hkm : k ≤ 4 + 65535) (hw : SessionP.Whole (x.hs.val.take k))
      (hc : x.ccs.val ≤ 2) (hre : decideOf (bs (x.hs.val.take k)) = .Retry → k = x.hs.val.length) :
      DecideWhy W hs0 r x (decideOf (bs (x.hs.val.take k)))
  /-- A header that the 1.3 client refuses before the ServerHello. -/
  | header (h5 : 5 ≤ r.length) (hle : r.length ≤ 5 + recLen r)
      (ht : ¬ (typeOk (recType r) ∧ recLen r ≤ 2 ^ 14)) : DecideWhy W hs0 r x .Tls13
  /-- A `change_cipher_spec` that isn't one octet of 1, or the third. -/
  | ccs (hr : WholeRec r) (ht : recType r = 20) (hl : recLen r ≤ 2 ^ 14) (hh : hs0 = [])
      (hq : ¬ (r.drop 5 = [1#u8] ∧ x.ccs.val ≤ 2)) : DecideWhy W hs0 r x .Tls13
  /-- Handshake octets past `4 + 65535`. -/
  | long (hr : WholeRec r) (ht : recType r = 22) (hl : recLen r ≤ 2 ^ 14) (hf : r.drop 5 ≠ [])
      (hb : 65535 + 4 < hs0.length + (r.drop 5).length) : DecideWhy W hs0 r x .Tls13

/-- The octets `b` that the inbox refuses: whole records `W` whose handshake octets `hs0` hold no
whole message, then a whole record `r` that is a `change_cipher_spec`, an alert, or a handshake
record whose octets start with a whole HelloRetryRequest. So `b` chooses no TLS 1.2. -/
def RefusedRec (b : List Std.U8) : Prop :=
  ∃ W hs0 r, b = W ++ r ∧ Plain W hs0 ∧ IsPartial (bs hs0) ∧ WholeRec r ∧ recLen r ≤ 2 ^ 14 ∧
    (recType r = 20 ∨ recType r = 21 ∨ (recType r = 22 ∧ ∃ k, 4 ≤ k ∧
      k ≤ (hs0 ++ r.drop 5).length ∧ SessionP.Whole ((hs0 ++ r.drop 5).take k) ∧
      decideOf (bs ((hs0 ++ r.drop 5).take k)) = .Retry))

/-- Why the inbox failed on the octets `b`. -/
inductive FailWhy (b : List Std.U8) : error.Error → Prop where
  /-- The 1.3 client refuses them with the same alert. -/
  | rejects {e : error.Error} {a : AlertDescription} (he : RecordP.errAlert e = some a)
      (hr : Rejects cfg h (bs b) (.waitSh h) a) (hw : RefusedRec b) : FailWhy b e
  /-- The server ended the connection. -/
  | ends {d : error.AlertDescription} {c : Std.U8} (hc : error.AlertDescription.code d = ok c)
      (he : Ends cfg h (bs b) c.val) (hw : RefusedRec b) : FailWhy b (.Peer d)
  /-- EmptyRecordsBound: an empty handshake record after 32 in a row. -/
  | emptyBound {W r : List Std.U8} (hb : b = W ++ r) (hW : EmptyTail W 32) (hr : WholeRec r)
      (ht : recType r = 22) (hf : r.drop 5 = []) : FailWhy b (.Bound .UnexpectedMessage .EmptyRecords)
  /-- HandshakeMessageBound: a handshake message whose length is over 65535. -/
  | headerBound {W hs0 r : List Std.U8} (hb : b = W ++ r) (hp : Pre cfg h W hs0)
      (hl : Msgs12P.HeaderTooLong (bs (hs0 ++ r.drop 5))) :
      FailWhy b (.Bound .UnexpectedMessage .HandshakeMessage)
  /-- HelloInputBound: more than `4 * MAX_RECORD` octets before the first message is whole. -/
  | inputBound (hb : 66580 < b.length) : FailWhy b (.Bound .UnexpectedMessage .HandshakeMessage)

/-- What `take` does with `data`, from an inbox whose octets are `rx0`. -/
def TakeOut (rx0 data : List Std.U8) (y : inbox.Taken × Std.Usize × inbox.Inbox) : Prop :=
  match y.1 with
  | .More => y.2.1.val = data.length ∧ y.2.2.rx.val = rx0 ++ data ∧ ∃ a, Undecided cfg h y.2.2 a
  | .Decide v => y.2.1.val ≤ data.length ∧ y.2.2.rx.val = rx0 ++ data.take y.2.1.val ∧
      ∃ W hs0 r, Plain W hs0 ∧ Pre cfg h W hs0 ∧ y.2.2.rx.val = W ++ r ∧ DecideWhy W hs0 r y.2.2 v ∧
        ∃ k, CcsCount W k ∧ (recType r = 22 → y.2.2.ccs.val = k)
  | .Fail e => y.2.1.val ≤ data.length ∧ FailWhy cfg h (rx0 ++ data.take y.2.1.val) e

theorem whole_part {D : List Std.U8} (hb : 5 ≤ D.length → D.length ≤ 5 + recLen D) :
    WholeRec D ∨ PartLen D := by
  by_cases h5 : 5 ≤ D.length
  · by_cases hw : D.length = 5 + recLen D
    · exact Or.inl ⟨h5, by omega⟩
    · exact Or.inr (Or.inr (by have := hb h5; omega))
  · exact Or.inr (Or.inl (by omega))

theorem part_not_whole {D : List Std.U8} (hp : PartLen D) : ¬ WholeRec D := by
  rintro ⟨h5, hl⟩; rcases hp with h | h <;> omega

/-- After `Seen::More`: the next record starts after a whole one. -/
theorem more_spec (rx hs : alloc.vec.Vec Std.U8) (ccs empty i5 a : Std.Usize)
    (ha : a.val ≤ rx.val.length)
    (hb : 5 ≤ (rx.val.drop a.val).length → (rx.val.drop a.val).length ≤ 5 + recLen (rx.val.drop a.val))
    {Q : ControlFlow ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × Std.Usize × Std.Usize ×
      Std.Usize × Std.Usize) (inbox.Taken × Std.Usize × inbox.Inbox) → Prop}
    (hw : WholeRec (rx.val.drop a.val) → Q (cont (rx, hs, ccs, empty, i5, alloc.vec.Vec.len rx)))
    (hp : PartLen (rx.val.drop a.val) → Q (cont (rx, hs, ccs, empty, i5, a))) :
    (do
      let o2 ← core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
        (alloc.vec.Vec.deref rx) { start := a }
      let s5 ← core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o2
      let i8 ← inbox.record_wanted s5
      if i8 = 0#usize then ok (cont (rx, hs, ccs, empty, i5, alloc.vec.Vec.len rx))
      else ok (cont (rx, hs, ccs, empty, i5, a))) ⦃ Q ⦄ := by
  have hd : (alloc.vec.Vec.deref rx).val = rx.val := SessionP.deref_val _
  obtain ⟨t, ht, htv⟩ := Msgs12P.from_get (alloc.vec.Vec.deref rx) a (by rw [hd]; exact ha)
  rw [hd] at htv
  simp only [ht, bind_ok, Msgs12P.unwrap_some]
  step with record_wanted_spec t (by rw [htv]; exact hb) as ⟨w, hwv⟩
  rw [htv] at hwv
  rcases whole_part hb with hwh | hpa
  · have h5 := hwh.1
    have h2 := hwh.2
    rw [if_neg (by omega)] at hwv
    have : w = 0#usize := by
      apply UScalar.eq_of_val_eq
      have z : (0#usize : Std.Usize).val = 0 := rfl
      rw [hwv, z]; omega
    rw [if_pos this, WP.spec_ok]; exact hw hwh
  · have : w ≠ 0#usize := by
      intro h0
      have := congrArg UScalar.val h0
      rw [hwv] at this
      have z : (0#usize : Std.Usize).val = 0 := rfl
      rw [z] at this
      by_cases h5 : (rx.val.drop a.val).length < 5
      · rw [if_pos h5] at this; omega
      · rw [if_neg h5] at this; rcases hpa with h | h <;> omega
    rw [if_neg this, WP.spec_ok]; exact hp hpa


theorem und_whole {x' : inbox.Inbox} (hpl : Plain x'.rx.val x'.hs.val) (hpre : Pre cfg h x'.rx.val x'.hs.val)
    (hc : x'.ccs.val ≤ 2) (he : x'.empty.val ≤ 32) (htl : EmptyTail x'.rx.val x'.empty.val)
    (hh : x'.hs.val.length ≤ 65539)
    (hr : x'.rx.val.length ≤ 66580) (hcc : CcsCount x'.rx.val x'.ccs.val) :
    Undecided cfg h x' (alloc.vec.Vec.len x'.rx).val := by
  have hl : (alloc.vec.Vec.len x'.rx).val = x'.rx.val.length := by simp
  rw [hl]
  refine ⟨le_refl _, ?_, ?_, ?_, hc, he, by rw [List.take_length]; exact htl, hh, hr,
    by rw [List.take_length]; exact hcc⟩
  · rw [List.take_length]; exact hpl
  · rw [List.take_length]; exact hpre
  · rw [List.drop_length]; exact Or.inl (by simp)

theorem retry_head {l : List Std.U8} (h4 : 4 ≤ l.length) (hr : decideOf (bs l) = .Retry) :
    l[0]!.val = 2 := by
  unfold decideOf at hr
  rw [SessionP.bs_get l 0 (by omega)] at hr
  by_contra hne
  rw [if_neg hne] at hr; cases hr

theorem take_loop_spec (rx0 : List Std.U8) (data : Slice Std.U8) (v v1 : alloc.vec.Vec Std.U8)
    (i i1 used a : Std.Usize) (hu : used.val ≤ data.val.length)
    (hv : v.val = rx0 ++ data.val.take used.val)
    (hx : Undecided cfg h ⟨v, v1, i, i1⟩ a.val) :
    inbox.Inbox.take_loop v v1 i i1 data used a ⦃ y => TakeOut cfg h rx0 data.val y ⦄ := by
  unfold inbox.Inbox.take_loop
  apply loop.spec_decr_nat
    (fun (y : (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × Std.Usize × Std.Usize × Std.Usize ×
      Std.Usize) => data.val.length - y.2.2.2.2.1.val)
    (fun y => y.2.2.2.2.1.val ≤ data.val.length ∧ y.1.val = rx0 ++ data.val.take y.2.2.2.2.1.val ∧
      Undecided cfg h ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1⟩ y.2.2.2.2.2.val)
  · rintro ⟨v, v1, i, i1, used, a⟩ ⟨hu, hv, hx⟩
    simp only at hu hv hx
    dsimp only
    unfold inbox.Inbox.take_loop.body
    have hdl : (Slice.len data).val = data.val.length := by rw [Slice.len_val]
    by_cases hlt : used < Slice.len data
    swap
    · rw [if_neg hlt, WP.spec_ok]
      have : used.val = data.val.length := by
        have : ¬ used.val < (Slice.len data).val := hlt; omega
      exact ⟨this, by rw [hv, this, List.take_length], _, hx⟩
    rw [if_pos hlt]
    have hlt' : used.val < data.val.length := by
      have : used.val < (Slice.len data).val := hlt; omega
    have hd : (alloc.vec.Vec.deref v).val = v.val := SessionP.deref_val _
    have hal := hx.le
    simp only at hal
    obtain ⟨t, ht, htv⟩ := Msgs12P.from_get (alloc.vec.Vec.deref v) a (by rw [hd]; exact hal)
    rw [hd] at htv
    simp only [ht, bind_ok, Msgs12P.unwrap_some]
    have hpart := hx.part
    simp only at hpart
    have hPb : 5 ≤ (v.val.drop a.val).length →
        (v.val.drop a.val).length ≤ 5 + recLen (v.val.drop a.val) := fun h5 => by
      rcases hpart with h | h <;> omega
    step with record_wanted_spec t (by rw [htv]; exact hPb) as ⟨want, hwant⟩
    rw [htv] at hwant
    have hw0 : 0 < want.val := by
      rw [hwant]; split <;> rcases hpart with h | h <;> omega
    step as ⟨i4, hi4⟩
    simp only [lift, bind_ok]
    generalize hnd : core.cmp.impls.OrdUsize.min want i4 = n
    have hn : n.val = min want.val i4.val := by rw [← hnd, core.cmp.impls.OrdUsize.min_val]
    rw [hdl] at hi4
    step as ⟨i5, hi5⟩
    obtain ⟨s2, hs2, hs2v⟩ := Rec12P.range_get data used i5 (by omega) (by omega)
    simp only [hs2, bind_ok, Msgs12P.unwrap_some]
    have hrx := hx.rx
    simp only at hrx
    have hs2l : s2.val.length = n.val := by rw [hs2v]; simp; omega
    have hwb : want.val ≤ 5 + 65535 := by
      rw [hwant]; split
      · omega
      · have : recLen (v.val.drop a.val) ≤ 65535 := by
          unfold recLen; have := (v.val.drop a.val)[3]!.hBounds; have := (v.val.drop a.val)[4]!.hBounds
          scalar_tac
        omega
    have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    step with SessionP.extend_max v s2 (by omega) as ⟨v2, hv2⟩
    have hv2' : v2.val = rx0 ++ data.val.take i5.val := by
      rw [hv2, hv, hs2v, List.append_assoc, hi5, Nat.add_sub_cancel_left, ← List.take_add]
    have hv2l : v2.val.length = v.val.length + n.val := by rw [hv2]; simp [hs2l]
    have hi5l : i5.val ≤ data.val.length := by omega
    have hmeas : data.val.length - i5.val < data.val.length - used.val := by omega
    step with max_hello_input as ⟨m, hm⟩
    by_cases hbig : alloc.vec.Vec.len v2 > m
    · rw [if_pos hbig, WP.spec_ok]
      have : 66580 < v2.val.length := by
        have : m.val < (alloc.vec.Vec.len v2).val := hbig; simp at this; omega
      exact ⟨hi5l, .inputBound (by rw [← hv2']; exact this)⟩
    rw [if_neg hbig]
    have hsmall : v2.val.length ≤ 66580 := by
      have : ¬ m.val < (alloc.vec.Vec.len v2).val := hbig; simp at this; omega
    have hx2 := hx
    obtain ⟨hle, hpl, hpre, -, hccs, hemp, htl, hhs, -, hcc⟩ := hx2
    simp only at hle hpl hpre hccs hemp htl hhs hcc
    have htake : v2.val.take a.val = v.val.take a.val := by
      rw [hv2, List.take_append_of_le_length hle]
    have hdrop : v2.val.drop a.val = v.val.drop a.val ++ s2.val := by
      rw [hv2, List.drop_append_of_le_length hle]
    have hsplit : v2.val = v.val.take a.val ++ v2.val.drop a.val := by
      rw [← htake, List.take_append_drop]
    have hDb : 5 ≤ (v2.val.drop a.val).length →
        (v2.val.drop a.val).length ≤ 5 + recLen (v2.val.drop a.val) := by
      intro h5
      rw [hdrop] at h5 ⊢
      by_cases hP5 : 5 ≤ (v.val.drop a.val).length
      · rw [recLen_app hP5]
        rw [hwant, if_neg (by omega)] at hn
        simp only [List.length_append] at h5 ⊢; omega
      · rw [hwant, if_pos (by omega)] at hn
        simp only [List.length_append] at h5 ⊢; omega
    apply WP.spec_bind (seen_spec ⟨v2, v1, i, i1⟩ a (by simp; omega) hemp hccs hhs (by simp; omega))
    rintro ⟨res, x'⟩ hso
    simp only [uncurry_apply_pair]
    simp only at hso
    have hv2a : a.val ≤ v2.val.length := by omega
    have hv2b : v2.val.length ≤ 2 ^ 20 := by omega
    set D := v2.val.drop a.val with hD
    set W := v.val.take a.val with hWd
    have hsp : v2.val = W ++ D := hsplit
    have hb' : rx0 ++ data.val.take i5.val = W ++ D := by rw [← hv2', hsp]
    replace hcc : CcsCount W i.val := hcc
    have hund : ∀ (x'' : inbox.Inbox), x''.rx = v2 → x''.hs = v1 → x''.ccs.val ≤ 2 →
        x''.empty = i1 → PartLen D → x''.ccs = i → Undecided cfg h x'' a.val := by
      intro x'' h1 h2 h3 h4 h5 h6
      refine ⟨by rw [h1]; exact hv2a, ?_, ?_, ?_, h3, by rw [h4]; exact hemp, ?_,
        by rw [h2]; exact hhs, by rw [h1]; exact hsmall, by rw [h1, h6, htake]; exact hcc⟩
      · rw [h1, h2, htake]; exact hpl
      · rw [h1, h2, htake]; exact hpre
      · rw [h1]; exact h5
      · rw [h1, h4, htake]; exact htl
    have mkW : 5 ≤ D.length → 5 + recLen D ≤ D.length → WholeRec D := fun h5 hw =>
      ⟨h5, by have := hDb h5; omega⟩
    cases hso with
    | short h5 =>
      apply more_spec v2 v1 i i1 i5 a hv2a hDb
      · intro hw; exfalso; have := hw.1; simp only at h5; omega
      · intro hp; exact ⟨hi5l, hv2', hund ⟨v2, v1, i, i1⟩ rfl rfl hccs rfl hp rfl, hmeas⟩
    | part h5 ht hl hp =>
      apply more_spec v2 v1 i i1 i5 a hv2a hDb
      · intro hw; exfalso; exact part_not_whole (Or.inr hp) hw
      · intro hp'; exact ⟨hi5l, hv2', hund ⟨v2, v1, i, i1⟩ rfl rfl hccs rfl hp' rfl, hmeas⟩
    | other h5 ht =>
      simp only [WP.spec_ok]
      exact ⟨hi5l, hv2', W, v1.val, D, by rw [hWd]; exact hpl, by rw [hWd]; exact hpre, hsp,
        .header h5 (hDb h5) ht, i.val, hcc, fun _ => rfl⟩
    | empty h5 ht hl hw hf he hc =>
      rename_i e
      have hwh : WholeRec D := mkW h5 hw
      apply more_spec v2 v1 i e i5 a hv2a hDb
      · intro _
        have hpl' : Plain v2.val v1.val := by
          have := hpl.snoc hwh (Or.inl ht) hl
          rw [if_pos ht, hf, List.append_nil, ← hsp] at this; exact this
        have hpre' : Pre cfg h v2.val v1.val := by
          have := pre_handshake cfg h hpre hwh ht hl (by rw [hf, List.append_nil]; exact hpre.1)
          rw [hf, List.append_nil, ← hsp] at this; exact this
        exact ⟨hi5l, hv2', und_whole cfg h (x' := ⟨v2, v1, i, e⟩) hpl' hpre' hccs hc
          (by have := htl.succ hwh ht hf; rw [← hsp, ← he] at this; exact this) hhs hsmall
          (by have := hcc.snoc hwh; rw [if_neg (by rw [ht]; decide), ← hsp] at this; exact this), hmeas⟩
      · intro hp; exact absurd hwh (part_not_whole hp)
    | emptyBound h5 ht hl hw hf he hc =>
      simp only [WP.spec_ok]
      have hwh : WholeRec D := mkW h5 hw
      have h32 : i1.val = 32 := by simp only at he hc; omega
      exact ⟨hi5l, .emptyBound hb' (by rw [← h32]; exact htl) hwh ht hf⟩
    | ccsMore h5 ht hl hw hh hc hq hc2 =>
      rename_i c
      have hwh : WholeRec D := mkW h5 hw
      apply more_spec v2 v1 c 0#usize i5 a hv2a hDb
      · intro _
        have hpre0 : Pre cfg h W [] := by rw [← hh]; exact hpre
        have hpl' : Plain v2.val v1.val := by
          have := hpl.snoc hwh (Or.inr (Or.inl ht)) hl
          rw [if_neg (by rw [ht]; decide), List.append_nil, ← hsp] at this; exact this
        have hpre' : Pre cfg h v2.val v1.val := by
          have := pre_ccs cfg h hpre0 hwh ht hq
          rw [← hsp, ← hh] at this; exact this
        exact ⟨hi5l, hv2', und_whole cfg h (x' := ⟨v2, v1, c, 0#usize⟩) hpl' hpre' hc2 (by simp) (.zero _) hhs hsmall
          (by have := hcc.snoc hwh; rw [if_pos ht, ← hsp, ← hc] at this; exact this),
          hmeas⟩
      · intro hp; exact absurd hwh (part_not_whole hp)
    | ccsDecide h5 ht hl hw hh hc hq =>
      rename_i c
      simp only [WP.spec_ok]
      have hwh : WholeRec D := mkW h5 hw
      exact ⟨hi5l, hv2', W, v1.val, D, hpl, hpre, hsp, .ccs hwh ht hl hh hq, i.val, hcc,
        fun h22 => by rw [ht] at h22; cases h22⟩
    | ccsInterleaved h5 ht hl hw hh =>
      simp only [WP.spec_ok]
      have hwh : WholeRec D := mkW h5 hw
      refine ⟨hi5l, .rejects rfl ?_ ⟨W, v1.val, D, hb', hpl, hpre.1, hwh, hl, Or.inl ht⟩⟩
      rw [hb']; exact rej_ccs_interleaved cfg h hpre hwh ht hh
    | hsBound h5 ht hl hw hf hb =>
      simp only [WP.spec_ok]
      have hwh : WholeRec D := mkW h5 hw
      exact ⟨hi5l, hv2', W, v1.val, D, hpl, hpre, hsp, .long hwh ht hl hf hb, i.val, hcc,
        fun _ => rfl⟩
    | alert h5 ht hl hw ha =>
      have hwh : WholeRec D := mkW h5 hw
      obtain ⟨a1, a2, a3⟩ := ha
      by_cases hne : v1.val = []
      · have hd0 : decide (v1.val ≠ []) = false := by simp [hne]
        rw [hd0] at a2 a3
        have hpre0 : Pre cfg h W [] := by rw [← hne]; exact hpre
        by_cases h2 : (D.drop 5).length = 2
        · obtain ⟨b1, b2⟩ := a3 rfl h2
          by_cases h90 : (D.drop 5)[1]!.val = 90
          · rw [b1 h90]
            apply more_spec v2 v1 i 0#usize i5 a hv2a hDb
            · intro _
              have hpl' : Plain v2.val v1.val := by
                have := hpl.snoc hwh (Or.inr (Or.inr ht)) hl
                rw [if_neg (by rw [ht]; decide), List.append_nil, ← hsp] at this; exact this
              have hpre' : Pre cfg h v2.val v1.val := by
                have := pre_cancel cfg h hpre0 hwh ht hl h2 h90
                rw [← hsp, ← hne] at this; exact this
              exact ⟨hi5l, hv2', und_whole cfg h (x' := ⟨v2, v1, i, 0#usize⟩) hpl' hpre' hccs (by simp)
                (.zero _) hhs hsmall
                (by have := hcc.snoc hwh; rw [if_neg (by rw [ht]; decide), ← hsp] at this; exact this),
                hmeas⟩
            · intro hp; exact absurd hwh (part_not_whole hp)
          · obtain ⟨d, hd, hcd⟩ := b2 h90
            rw [hd, WP.spec_ok]
            refine ⟨hi5l, .ends hcd ?_ ⟨W, v1.val, D, hb', hpl, hpre.1, hwh, hl, Or.inr (Or.inl ht)⟩⟩
            rw [hb']; exact ends_alert cfg h hpre0 hwh ht hl h2 h90
        · rw [a2 rfl h2, WP.spec_ok]
          refine ⟨hi5l, .rejects rfl ?_ ⟨W, v1.val, D, hb', hpl, hpre.1, hwh, hl, Or.inr (Or.inl ht)⟩⟩
          rw [hb']; exact rej_alert_size cfg h hpre hwh ht hl h2
      · have hd1 : decide (v1.val ≠ []) = true := by simp [hne]
        rw [hd1] at a1
        rw [a1 rfl, WP.spec_ok]
        refine ⟨hi5l, .rejects rfl ?_ ⟨W, v1.val, D, hb', hpl, hpre.1, hwh, hl, Or.inr (Or.inl ht)⟩⟩
        rw [hb']; exact rej_alert_interleaved cfg h hpre hwh ht hl hne
    | hello h5 ht hl hw hf hb hv hr =>
      rename_i res hs'
      have hwh : WholeRec D := mkW h5 hw
      have hplh : Plain v2.val hs'.val := by
        have := hpl.snoc hwh (Or.inl ht) hl
        rw [if_pos ht, ← hsp, ← hv] at this; exact this
      unfold ShOut at hr
      rcases res with (_ | v') | e
      · obtain ⟨hq, hqb⟩ := hr
        apply more_spec v2 hs' i 0#usize i5 a hv2a hDb
        · intro _
          have hpre' : Pre cfg h v2.val hs'.val := by
            have := pre_handshake cfg h hpre hwh ht hl (by rw [← hv]; exact hq)
            rw [← hsp, ← hv] at this; exact this
          have hl' : hs'.val.length ≤ 65539 := by
            by_cases h4 : 4 ≤ hs'.val.length
            · have := hqb h4; omega
            · omega
          exact ⟨hi5l, hv2', und_whole cfg h (x' := ⟨v2, hs', i, 0#usize⟩) hplh hpre' hccs (by simp)
            (.zero _) hl' hsmall
            (by have := hcc.snoc hwh; rw [if_neg (by rw [ht]; decide), ← hsp] at this; exact this),
            hmeas⟩
        · intro hp; exact absurd hwh (part_not_whole hp)
      · obtain ⟨k, hk4, hk, hkm, hwk, hvk, hre⟩ := hr
        simp only [WP.spec_ok]
        refine ⟨hi5l, hv2', W, v1.val, D, hpl, hpre, hsp, ?_⟩
        rw [hvk]
        exact ⟨.peek hwh ht hl hv hk4 hk hkm hwk hccs (by rw [← hvk]; exact hre), i.val, hcc,
          fun _ => rfl⟩
      · simp only [WP.spec_ok]
        rcases hr with ⟨he, htl⟩ | ⟨he, k, hk4, hkl, hwk, hrk⟩
        · subst he
          refine ⟨hi5l, .headerBound hb' hpre (by rw [← hv]; exact htl)⟩
        · subst he
          rw [hv] at hkl hwk hrk
          refine ⟨hi5l, .rejects rfl ?_ ⟨W, v1.val, D, hb', hpl, hpre.1, hwh, hl,
            Or.inr (Or.inr ⟨ht, k, hk4, le_of_lt hkl, hwk, hrk⟩)⟩⟩
          rw [hb']
          exact rej_split cfg h hpre hwh ht hl hkl hwk (retry_head (by rw [List.length_take]; exact Nat.le_min.mpr ⟨hk4, le_trans hk4 (le_of_lt hkl)⟩) hrk)
  · exact ⟨hu, hv, hx⟩

/-- The empty inbox is undecided. -/
theorem undecided_empty :
    Undecided cfg h ⟨alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, 0#usize, 0#usize⟩ 0 := by
  refine ⟨by simp, ?_, ?_, ?_, by simp, by simp, .zero _, by simp, by simp, by simpa using CcsCount.nil⟩
  · simpa using Plain.nil
  · simpa using pre_start cfg h
  · exact Or.inl (by simp)

/-- `Inbox::new`: no octets yet. -/
theorem new_spec : inbox.Inbox.new ⦃ x => x.rx.val = [] ∧ Undecided cfg h x 0 ⦄ := by
  unfold inbox.Inbox.new
  rw [WP.spec_ok]
  exact ⟨rfl, undecided_empty cfg h⟩

/-- `take`: the records of `data` up to the choice, or all of it while there is none. -/
theorem take_spec (x : inbox.Inbox) {a : Nat} (hx : Undecided cfg h x a) (data : Slice Std.U8) :
    inbox.Inbox.take x data ⦃ p => TakeOut cfg h x.rx.val data.val (p.1.1, p.1.2, p.2) ⦄ := by
  unfold inbox.Inbox.take
  have hd : (alloc.vec.Vec.deref x.rx).val = x.rx.val := SessionP.deref_val _
  have hsp : (alloc.vec.Vec.deref x.rx).val = x.rx.val.take a ++ x.rx.val.drop a := by
    rw [hd, List.take_append_drop]
  step with record_start_spec (alloc.vec.Vec.deref x.rx) hsp hx.plain.recs hx.part
    (by rw [hd]; have := hx.rx; omega) as ⟨a', ha'⟩
  have ha : a'.val = a := by rw [ha', List.length_take]; have := hx.le; omega
  apply WP.spec_bind (take_loop_spec cfg h x.rx.val data x.rx x.hs x.ccs x.empty 0#usize a'
    (by simp) (by simp) (by rw [ha]; exact hx))
  rintro ⟨t, n, y⟩ hy
  simp only [uncurry_apply_pair, WP.spec_ok]
  exact hy

end Take

end TlsClient.InboxP
