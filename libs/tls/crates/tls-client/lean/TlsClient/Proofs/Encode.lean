import TlsClient.Proofs.Checks

/-!
# The ClientHello encoder (RFC 9846 section 4.2.2)

`encode_client_hello` writes `Tls.Spec.encodeClientHello` of the same fields. A refusal means that
the fields have no encoding or that the buffer is too short for it.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.EncodeP

open TlsClient.CodecP
open TlsClient.MessageP
open TlsClient.ChecksP (ok_of_spec nats)
open Tls.Spec (EncodeError)

/-- What a writer call returns: its result, the writer, and the buffer handed back. -/
abbrev Ret (α : Type) := core.result.Result α codec.Overflow × codec.Writer × (codec.Writer → codec.Writer)

/-- The octets `p` follow what `w0` held, in the same buffer. -/
structure St (w0 : codec.Writer) (p : ByteArray) (w : codec.Writer) : Prop where
  held : wr w = wr w0 ++ p
  wf : WWf w
  buf : w.out.length = w0.out.length

/-- The caller gets the writer's buffer back. -/
def Back (b : codec.Writer → codec.Writer) : Prop := ∀ v, (b v).out = v.out

/-- The room left in a writer. -/
def room (w : codec.Writer) : Nat := w.out.length - w.len.val

/-- A call writes `E` after what `w` held; it refuses only when `E` is refused or has no room. -/
def Emit {α : Type} (w : codec.Writer) (E : Except EncodeError ByteArray) (x : Ret α) : Prop :=
  match x.1 with
    | .Ok _ => ∃ e, E = .ok e ∧ St w e x.2.1
    | .Err _ => ∀ e, E = .ok e → room w < e.size

theorem St.refl {w : codec.Writer} (h : WWf w) : St w ByteArray.empty w :=
  ⟨by simp, h, rfl⟩

theorem St.trans {w0 w w' : codec.Writer} {p e : ByteArray} (h : St w0 p w) (h' : St w e w') :
    St w0 (p ++ e) w' :=
  ⟨by rw [h'.held, h.held, ByteArray.append_assoc], h'.wf, h'.buf.trans h.buf⟩

theorem wr_size {w : codec.Writer} (h : WWf w) : (wr w).size = w.len.val := by
  unfold WWf Slice.length at h; simp [wr]; omega

theorem St.len {w0 w : codec.Writer} {p : ByteArray} (h0 : WWf w0) (h : St w0 p w) :
    w.len.val = w0.len.val + p.size := by
  have := congrArg ByteArray.size h.held
  rw [ByteArray.size_append, wr_size h.wf, wr_size h0] at this; exact this

theorem St.room {w0 w : codec.Writer} {p : ByteArray} (h0 : WWf w0) (h : St w0 p w) :
    room w + p.size = room w0 := by
  have := h.len h0
  have hb := h.buf
  have hw := h.wf
  unfold WWf at hw
  unfold EncodeP.room; omega

theorem emit_of_writes {w : codec.Writer} {e : ByteArray} {x : Ret Unit}
    (h : Writes w e (x.1, x.2.1)) : Emit w (.ok e) x := by
  obtain ⟨r, w', b⟩ := x
  cases r with
  | Ok u => exact ⟨e, rfl, h.1, h.2.1, h.2.2⟩
  | Err o => intro e' he; simp only [Except.ok.injEq] at he; rw [← he]; exact h.2

theorem spec_and {α : Type} {m : Result α} {P Q : α → Prop} (h : m ⦃ P ⦄) (h' : m ⦃ Q ⦄) :
    m ⦃ x => P x ∧ Q x ⦄ := by
  obtain ⟨a, rfl, ha⟩ := ok_of_spec h
  rw [WP.spec_ok] at h' ⊢; exact ⟨ha, h'⟩

/-! ## The buffer handed back -/

/-- Whatever a call returns hands the caller the writer's buffer. -/
def BackR {α : Type} (m : Result (Ret α)) : Prop := ∀ x, m = ok x → Back x.2.2

theorem back_ok {α : Type} {r : core.result.Result α codec.Overflow} {w : codec.Writer}
    {b : codec.Writer → codec.Writer} (h : Back b) : BackR (ok (r, w, b)) := by
  intro x hx; rw [ok.injEq] at hx; rw [← hx]; exact h

theorem back_bind {α β : Type} {m : Result β} {k : β → Result (Ret α)} (h : ∀ a, BackR (k a)) :
    BackR (Std.bind m k) := by
  intro x hx
  cases m with
  | ret a => exact h a x (by rwa [bind_ok] at hx)
  | vis i k => rw [bind_vis] at hx; simp at hx
  | div => rw [bind_div] at hx; simp at hx

theorem back_call {α β : Type} {m : Result (Ret β)}
    {k : core.result.Result β codec.Overflow → codec.Writer → (codec.Writer → codec.Writer) →
      Result (Ret α)}
    (hm : BackR m) (h : ∀ r w b, Back b → BackR (k r w b)) :
    BackR (Std.bind m (uncurry fun r => uncurry fun w b => k r w b)) := by
  intro x hx
  cases m with
  | ret a =>
    obtain ⟨r, w, b⟩ := a
    exact h r w b (hm _ rfl) x (by rwa [bind_ok] at hx)
  | vis i k => rw [bind_vis] at hx; simp at hx
  | div => rw [bind_div] at hx; simp at hx

/-- A call whose `BackR` is known; each function below adds its own. -/
syntax "back_known" : tactic

/-- Walks a function's body to its returns. -/
macro "backs" : tactic =>
  `(tactic| repeat' first
    | (refine back_ok ?_; intro v; simp_all only [Back]; done)
    | (refine back_call (by back_known) ?_; intro _ _ _ _)
    | split
    | (refine back_bind ?_; intro _))

theorem bytes_back (w : codec.Writer) (b : Slice Std.U8) : BackR (codec.Writer.bytes w b) := by
  unfold codec.Writer.bytes
  backs

macro_rules | `(tactic| back_known) => `(tactic| exact bytes_back _ _)

theorem uint_back (w : codec.Writer) (n v : Std.Usize) : BackR (codec.Writer.uint w n v) := by
  unfold codec.Writer.uint
  backs

macro_rules | `(tactic| back_known) => `(tactic| exact uint_back _ _ _)

theorem u8_back (w : codec.Writer) (v : Std.U8) : BackR (codec.Writer.u8 w v) := by
  unfold codec.Writer.u8
  backs

macro_rules | `(tactic| back_known) => `(tactic| exact u8_back _ _)

theorem u16_back (w : codec.Writer) (v : Std.U16) : BackR (codec.Writer.u16 w v) := by
  unfold codec.Writer.u16
  backs

macro_rules | `(tactic| back_known) => `(tactic| exact u16_back _ _)

theorem vector_back (w : codec.Writer) (n : Std.Usize) (b : Slice Std.U8) : BackR (codec.Writer.vector w n b) := by
  unfold codec.Writer.vector
  backs

macro_rules | `(tactic| back_known) => `(tactic| exact vector_back _ _ _)

theorem start_back (w : codec.Writer) (n : Std.Usize) : BackR (codec.Writer.start_vector w n) := by
  unfold codec.Writer.start_vector
  backs

macro_rules | `(tactic| back_known) => `(tactic| exact start_back _ _)

theorem end_back (w : codec.Writer) (a n : Std.Usize) : BackR (codec.Writer.end_vector w a n) := by
  unfold codec.Writer.end_vector
  backs

macro_rules | `(tactic| back_known) => `(tactic| exact end_back _ _ _)

/-- An entry's `write` hands its writer back. -/
def EntryBack {T : Type} (E : messages.Entry T) : Prop := ∀ t w, BackR (E.write t w)

theorem server_name_back (w : codec.Writer) (n : Option (Slice Std.U8)) :
    BackR (messages.write_server_name w n) := by
  unfold messages.write_server_name
  backs

macro_rules | `(tactic| back_known) => `(tactic| exact server_name_back _ _)

theorem cookie_back (w : codec.Writer) (n : Option (Slice Std.U8)) :
    BackR (messages.write_cookie w n) := by
  unfold messages.write_cookie
  backs

macro_rules | `(tactic| back_known) => `(tactic| exact cookie_back _ _)

/-! ## A list of entries -/

/-- The encodings of a list's entries, in order. -/
def encAll {T : Type} (enc : T → Except EncodeError ByteArray) : List T → Except EncodeError ByteArray
  | [] => .ok ByteArray.empty
  | x :: xs => match enc x with
    | .error e => .error e
    | .ok a => match encAll enc xs with
      | .error e => .error e
      | .ok b => .ok (a ++ b)

theorem encAll_snoc {T : Type} (enc : T → Except EncodeError ByteArray) (x : T) : ∀ xs : List T,
    encAll enc (xs ++ [x]) = match encAll enc xs with
      | .error e => .error e
      | .ok a => match enc x with
        | .error e => .error e
        | .ok b => .ok (a ++ b)
  | [] => by simp only [List.nil_append, encAll]; cases enc x <;> simp
  | y :: ys => by
    simp only [List.cons_append, encAll, encAll_snoc enc x ys]
    cases enc y with
    | error e => rfl
    | ok a =>
      cases encAll enc ys with
      | error e => rfl
      | ok b => cases enc x <;> simp [ByteArray.append_assoc]

theorem encAll_append {T : Type} (enc : T → Except EncodeError ByteArray) {xs ys : List T}
    {e : ByteArray} (h : encAll enc (xs ++ ys) = .ok e) :
    ∃ a b, encAll enc xs = .ok a ∧ encAll enc ys = .ok b ∧ e = a ++ b := by
  induction xs generalizing e with
  | nil => exact ⟨_, e, rfl, h, by simp⟩
  | cons x xs ih =>
    simp only [List.cons_append, encAll] at h ⊢
    cases hx : enc x with
    | error d => rw [hx] at h; simp at h
    | ok a =>
      rw [hx] at h
      simp only at h
      cases hr : encAll enc (xs ++ ys) with
      | error d => rw [hr] at h; simp at h
      | ok r =>
        obtain ⟨a', b', ha, hb, rfl⟩ := ih hr
        rw [hr] at h
        simp only [Except.ok.injEq] at h
        exact ⟨a ++ a', b', by rw [ha], hb, by rw [← h, ByteArray.append_assoc]⟩

/-- The entries of a prefix take no more octets than the whole list. -/
theorem encAll_take {T : Type} (enc : T → Except EncodeError ByteArray) (l : List T) (n : Nat)
    {e : ByteArray} (h : encAll enc l = .ok e) : ∃ a, encAll enc (l.take n) = .ok a ∧ a.size ≤ e.size := by
  rw [← List.take_append_drop n l] at h
  obtain ⟨a, b, ha, _, rfl⟩ := encAll_append enc h
  exact ⟨a, ha, by simp⟩

/-- An entry's `write` writes `enc` of it. -/
structure EntryOk {T : Type} (E : messages.Entry T) (enc : T → Except EncodeError ByteArray) :
    Prop where
  emit : ∀ t w, WWf w → E.write t w ⦃ x => Emit w (enc t) x ⦄
  back : EntryBack E

theorem entries_spec {T : Type} {E : messages.Entry T} {enc : T → Except EncodeError ByteArray}
    (h : EntryOk E enc) (w : codec.Writer) (l : Slice T) (hw : WWf w) :
    messages.write_entries E w l ⦃ x => Emit w (encAll enc l.val) x ∧ Back x.2.2 ⦄ := by
  unfold messages.write_entries messages.write_entries_loop
  apply WP.spec_bind (Pₘ := fun (s, i, res, b) => (∀ v, b v = v) ∧ match res with
    | .Ok _ => ∃ e, encAll enc l.val = .ok e ∧ St w e { out := s, len := i }
    | .Err _ => ∀ e, encAll enc l.val = .ok e → room w < e.size)
  · apply loop.spec_decr_nat (fun (s : (codec.Writer → Slice Std.U8) × codec.Writer × Std.Usize ×
        core.result.Result Unit codec.Overflow) => match s.2.2.2 with
          | .Ok _ => l.length - s.2.2.1.val + 1
          | .Err _ => 0)
      (fun s => (∀ v, s.1 v = v.out) ∧ match s.2.2.2 with
        | .Ok _ => s.2.2.1.val ≤ l.length ∧
            ∃ e, encAll enc (l.val.take s.2.2.1.val) = .ok e ∧ St w e s.2.1
        | .Err _ => ∀ e, encAll enc l.val = .ok e → room w < e.size)
    · rintro ⟨b, w1, i, res⟩ ⟨hb, hs⟩
      simp only [uncurry_apply_pair]
      unfold messages.write_entries_loop.body
      cases res with
      | Err o =>
        simp only [core.result.Result.is_ok, bind_ok, Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨fun v => hb _, hs⟩
      | Ok u =>
        obtain ⟨hi, e, he, hst⟩ := hs
        simp only [core.result.Result.is_ok, bind_ok, ite_true]
        split
        · rename_i hlt
          have hlt' : i.val < l.val.length := by scalar_tac
          step as ⟨t, ht⟩
          apply WP.spec_bind (spec_and (h.emit t w1 hst.wf)
            (P := _) (Q := fun x => Back x.2.2) (by
              obtain ⟨x, hx, _⟩ := ok_of_spec (h.emit t w1 hst.wf)
              rw [hx, WP.spec_ok]; exact h.back t w1 x hx))
          rintro ⟨r, w2, b2⟩ ⟨hem, hb2⟩
          simp only [uncurry_apply_pair]
          step as ⟨i2, hi2⟩
          have htk : l.val.take i2.val = l.val.take i.val ++ [t] := by
            rw [hi2, List.take_succ_eq_append_getElem hlt', ht]
          refine ⟨fun v => (hb _).trans (hb2 v), ?_, ?_⟩
          · cases r with
            | Ok u' =>
              obtain ⟨e2, he2, hst2⟩ := hem
              refine ⟨by simp only [Slice.length]; omega, e ++ e2, ?_, hst.trans hst2⟩
              rw [htk, encAll_snoc, he]; simp only; rw [he2]
            | Err o =>
              intro f hf
              obtain ⟨a, ha, hle⟩ := encAll_take enc l.val i2.val hf
              rw [htk, encAll_snoc, he] at ha
              simp only at ha
              cases he2 : enc t with
              | error d => rw [he2] at ha; simp at ha
              | ok e2 =>
                rw [he2] at ha
                simp only [Except.ok.injEq] at ha
                have h1 := hem e2 he2
                have h2 : room w1 + e.size = room w := hst.room hw
                rw [← ha, ByteArray.size_append] at hle
                omega
          · have hl : l.length = l.val.length := rfl
            cases r <;> simp only <;> omega
        · rename_i hge
          simp only [WP.spec_ok]
          refine ⟨fun v => hb _, e, ?_, hst⟩
          rw [← he, List.take_of_length_le (by scalar_tac)]
    · refine ⟨fun v => by cases v; rfl, Nat.zero_le _, ByteArray.empty, rfl, St.refl hw⟩
  · rintro ⟨s, i, res, b⟩ ⟨hb, hs⟩
    show ok _ ⦃ _ ⦄
    rw [WP.spec_ok]
    refine ⟨?_, fun v => hb _⟩
    unfold Emit
    cases res <;> exact hs

/-! ## Vectors -/

theorem bytes_emit (w : codec.Writer) (b : Slice Std.U8) (hw : WWf w) :
    codec.Writer.bytes w b ⦃ x => Emit w (.ok (bs b.val)) x ⦄ :=
  WP.spec_mono (bytes_spec w b hw) fun _ h => emit_of_writes h

theorem u8_emit (w : codec.Writer) (v : Std.U8) (hw : WWf w) :
    codec.Writer.u8 w v ⦃ x => Emit w (.ok (Tls.Spec.u8 v.val)) x ⦄ :=
  WP.spec_mono (w_u8_spec w v hw) fun _ h => emit_of_writes h

theorem u16_emit (w : codec.Writer) (v : Std.U16) (hw : WWf w) :
    codec.Writer.u16 w v ⦃ x => Emit w (.ok (Tls.Spec.u16 v.val)) x ⦄ :=
  WP.spec_mono (w_u16_spec w v hw) fun _ h => emit_of_writes h

/-- A vector with a `width`-octet length prefix, refused when its length does not fit. -/
def framed (width : Nat) (E : Except EncodeError ByteArray) : Except EncodeError ByteArray :=
  match E with
  | .error e => .error e
  | .ok b => if b.size < 256 ^ width then .ok (Tls.Spec.uintBytes width b.size ++ b)
    else .error .tooLarge

theorem uint_emit (w : codec.Writer) (n v : Std.Usize) (hw : WWf w) (h1 : 1 ≤ n.val)
    (h4 : n.val ≤ 4) :
    codec.Writer.uint w n v ⦃ x => Emit w (Tls.Spec.Encoder.uint n.val v.val) x ⦄ := by
  apply WP.spec_mono (w_uint_spec w n v hw h1 h4)
  rintro ⟨r, w', b⟩ h
  cases hE : Tls.Spec.Encoder.uint n.val v.val with
  | ok e => rw [hE] at h; exact emit_of_writes h
  | error d =>
    rw [hE] at h
    obtain ⟨hr, _⟩ := h
    simp only at hr
    subst hr
    intro e he; simp at he

theorem uintBytes_size (n v : Nat) (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    (Tls.Spec.uintBytes n v).size = n := by
  obtain h | h | h | h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := (by omega)
  all_goals (subst h; simp [Tls.Spec.uintBytes, ByteArray.size])

theorem vector_emit (w : codec.Writer) (n : Std.Usize) (b : Slice Std.U8) (hw : WWf w)
    (h1 : 1 ≤ n.val) (h4 : n.val ≤ 4) :
    codec.Writer.vector w n b ⦃ x => Emit w (framed n.val (.ok (bs b.val))) x ⦄ := by
  unfold codec.Writer.vector framed
  apply WP.spec_bind (uint_emit w n (Slice.len b) hw h1 h4)
  rintro ⟨r, w1, b1⟩ h
  have hlen : (Slice.len b).val = (bs b.val).size := by simp
  simp only [Tls.Spec.Encoder.uint, hlen] at h
  cases r with
  | Err o =>
    question
    intro e he
    by_cases hf : (bs b.val).size < 256 ^ n.val
    · simp only [hf, ite_true, Except.ok.injEq] at he
      have := h _ (by simp only [hf, ite_true]; rfl)
      rw [← he, ByteArray.size_append]; omega
    · simp only [hf, ite_false] at he; simp at he
  | Ok u =>
    obtain ⟨e, he, hst⟩ := h
    question
    by_cases hf : (bs b.val).size < 256 ^ n.val
    · simp only [hf, ite_true] at he ⊢
      have he' : Tls.Spec.uintBytes n.val (bs b.val).size = e := by
        have : Except.ok (Tls.Spec.uintBytes n.val (bs b.val).size) = (Except.ok e : Except EncodeError _) := he
        simpa using this
      apply WP.spec_bind (bytes_emit w1 b hst.wf)
      rintro ⟨r2, w2, b2⟩ h2
      question
      cases r2 with
      | Ok u2 =>
        obtain ⟨e2, he2, hst2⟩ := h2
        simp only [Except.ok.injEq] at he2
        exact ⟨_, rfl, by rw [he', he2]; exact hst.trans hst2⟩
      | Err o =>
        intro f hf'
        have := h2 _ rfl
        have hr : room w1 + e.size = room w := hst.room hw
        simp only [Except.ok.injEq] at hf'
        rw [← hf', ByteArray.size_append, he']; omega
    · simp only [hf, ite_false] at he; exact absurd he (by intro h; cases h)

/-! ## A length prefix filled afterwards -/

/-- `start_vector`: reserves `n` octets and returns where they are. -/
theorem start_spec (w : codec.Writer) (n : Std.Usize) (hw : WWf w) (h1 : 1 ≤ n.val)
    (h4 : n.val ≤ 4) :
    codec.Writer.start_vector w n ⦃ x => match x.1 with
      | .Ok a => a = w.len ∧ St w (Tls.Spec.uintBytes n.val 0) x.2.1
      | .Err _ => room w < n.val ⦄ := by
  unfold codec.Writer.start_vector
  apply WP.spec_bind (uint_emit w n 0#usize hw h1 h4)
  rintro ⟨r, w1, b1⟩ h
  have h0 : Tls.Spec.Encoder.uint n.val (0#usize).val = .ok (Tls.Spec.uintBytes n.val 0) := by
    simp only [Tls.Spec.Encoder.uint]; rw [ite_of_pos (by simp)]; rfl
  cases r with
  | Ok u =>
    obtain ⟨e, he, hst⟩ := h
    rw [h0] at he
    simp only [Except.ok.injEq] at he
    question
    exact ⟨trivial, by rw [he]; exact hst⟩
  | Err o =>
    have := h _ h0
    question
    rw [uintBytes_size _ _ h1 h4] at this; exact this

theorem take_patch (l x : List Std.U8) (at_ n len : Nat) (hx : x.length = n)
    (h1 : at_ + n ≤ len) (h2 : len ≤ l.length) :
    (l.setSlice! at_ x).take len =
      (l.take len).take at_ ++ x ++ (l.take len).drop (at_ + n) := by
  have hl : (l.take at_).length = at_ := by simp; omega
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl x.length), List.append_assoc,
    List.take_append, hl, List.take_append, hx, List.append_assoc, List.take_take,
    List.take_take, List.take_of_length_le (l := x) (by omega), List.drop_take]
  rw [show min len at_ = at_ from by omega, show min at_ len = at_ from by omega,
    show len - at_ - n = len - (at_ + n) from by omega]

/-- Replaces the middle of a written string. -/
theorem patch_bytes (l x : List Std.U8) (X Z B : ByteArray) (h : bs l = X ++ Z ++ B) :
    bs (l.take X.size ++ x ++ l.drop (X.size + Z.size)) = X ++ bs x ++ B := by
  have hd : l.map w8 = X.data.toList ++ (Z.data.toList ++ B.data.toList) := by
    have := congrArg (fun b : ByteArray => b.data.toList) h
    simpa [bs_data] using this
  have hX : X.size = X.data.toList.length := rfl
  have hZ : Z.size = Z.data.toList.length := rfl
  apply bs_eq_of_data
  simp only [List.map_append, List.map_take, List.map_drop, hd, ByteArray.data_append,
    Array.toList_append, bs_data]
  rw [hX, hZ, List.take_left, ← List.append_assoc X.data.toList, ← List.length_append,
    List.drop_left]

/-- `end_vector`: fills the prefix reserved `n` octets before the vector's contents `b`. -/
theorem end_spec (w0 w : codec.Writer) (a n : Std.Usize) (q b : ByteArray) (hw : WWf w0)
    (h : St w0 (q ++ Tls.Spec.uintBytes n.val 0 ++ b) w) (ha : a.val = w0.len.val + q.size)
    (h1 : 1 ≤ n.val) (h4 : n.val < 4) :
    codec.Writer.end_vector w a n ⦃ x => match x.1 with
      | .Ok _ => b.size < 256 ^ n.val ∧ St w0 (q ++ Tls.Spec.uintBytes n.val b.size ++ b) x.2.1
      | .Err _ => ¬ b.size < 256 ^ n.val ⦄ := by
  have hz := uintBytes_size n.val 0 h1 (by omega)
  have hlen := h.len hw
  simp only [ByteArray.size_append, hz] at hlen
  have hwf := h.wf
  unfold WWf at hwf
  have hp := pow_le_u32 n.val (by omega)
  unfold codec.Writer.end_vector
  step as ⟨i, hi⟩
  step as ⟨len, hln⟩
  have hlb : len.val = b.size := by omega
  rw [ite_of_pos (show n < 4#usize from h4)]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  case hy =>
    have := System.Platform.numBits_eq
    rcases this with h | h <;> rw [h] <;> omega
  have hpow : (2 ^ (8 * n.val) : Nat) = 256 ^ n.val := by
    rw [Nat.pow_mul]
  split
  · rename_i hne
    simp only [WP.spec_ok]
    intro hv
    have : len.val >>> i1.val = 0 := by
      rw [Nat.shiftRight_eq_div_pow, hi1, hpow, hlb]; exact Nat.div_eq_of_lt hv
    have h0 : i2 = 0#usize := UScalar.val_eq_imp _ _ (by rw [hi2, this]; rfl)
    simp [h0] at hne
  · rename_i heq
    have hsmall : b.size < 256 ^ n.val := by
      have h0 : i2.val = 0 := by simpa using heq
      rw [hi2, Nat.shiftRight_eq_div_pow, hi1, hpow, hlb] at h0
      exact (Nat.div_eq_zero_iff_lt (by positivity)).mp h0
    step as ⟨r, hr1, hr2⟩
    obtain ⟨val, hval, hvv⟩ := hr1 (by omega)
    subst hval
    simp only [core.result.Result.map_err_ok]
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only [lift, bind_ok]
    step as ⟨i3, hi3⟩
    step as ⟨s, back, hs, hsl, hback⟩
    step as ⟨i4, hi4⟩
    step as ⟨s1, hs1, _⟩
    have hbe : bs s1.val = Tls.Spec.uintBytes n.val b.size := by
      apply bs_eq_of_data
      rw [hs1, ← uintBytes_drop _ _ h1 (by omega), ← hlb, ← hvv, ← u32_bytes]
      simp [Array.to_slice, List.map_drop, hi4]
    have hs1l : s1.val.length = n.val := by
      have := congrArg ByteArray.size hbe
      rw [bs_size, uintBytes_size _ _ h1 (by omega)] at this; exact this
    step as ⟨s2, hs2⟩
    · simp only [Slice.length] at *; omega
    have hlo : s2.val.length = n.val := by rw [hs2]; exact hs1l
    have hol : w.out.length = w.out.val.length := rfl
    have hX : (wr w0 ++ q).size = a.val := by rw [ByteArray.size_append, wr_size hw]; omega
    refine ⟨hsmall, ?_, ?_, ?_⟩
    · have hh := h.held
      unfold wr at hh ⊢
      simp only [hback, Slice.setSlice!_val]
      rw [take_patch _ _ _ n.val _ hlo (by omega) (by omega)]
      rw [show bs (w0.out.val.take w0.len.val) = wr w0 from rfl] at hh ⊢
      have := patch_bytes (w.out.val.take w.len.val) s2.val (wr w0 ++ q)
        (Tls.Spec.uintBytes n.val 0) b (by rw [hh]; simp only [ByteArray.append_assoc])
      rw [hX, hz, hs2, hbe] at this
      rw [hs2, this]
      simp only [ByteArray.append_assoc]
    · simp only [WWf, Slice.length, hback, Slice.setSlice!_val, length_setSlice]; omega
    · simp only [Slice.length, hback, Slice.setSlice!_val, length_setSlice]
      have := h.buf; simp only [Slice.length] at this; exact this

/-! ## Extensions -/

theorem ok_inj {a b : ByteArray} (h : (Except.ok a : Except EncodeError ByteArray) = .ok b) :
    a = b := by injection h

/-- One encoding after another. -/
def cat (E1 E2 : Except EncodeError ByteArray) : Except EncodeError ByteArray :=
  match E1 with
  | .error e => .error e
  | .ok a => match E2 with
    | .error e => .error e
    | .ok b => .ok (a ++ b)

theorem cat_ok {E1 E2 : Except EncodeError ByteArray} {e : ByteArray} (h : cat E1 E2 = .ok e) :
    ∃ a b, E1 = .ok a ∧ E2 = .ok b ∧ e = a ++ b ∧ e.size = a.size + b.size := by
  unfold cat at h
  cases E1 with
  | error d => simp at h
  | ok a =>
    cases E2 with
    | error d => simp at h
    | ok b =>
      simp only [Except.ok.injEq] at h
      exact ⟨a, b, rfl, rfl, h.symm, by rw [← h, ByteArray.size_append]⟩

theorem framed_ok {n : Nat} (h1 : 1 ≤ n) (h4 : n ≤ 4) {E : Except EncodeError ByteArray}
    {e : ByteArray} (h : framed n E = .ok e) : ∃ b, E = .ok b ∧ b.size < 256 ^ n ∧
      e = Tls.Spec.uintBytes n b.size ++ b ∧ e.size = n + b.size := by
  unfold framed at h
  cases E with
  | error d => simp at h
  | ok b =>
    simp only at h
    split at h
    · rename_i hlt
      simp only [Except.ok.injEq] at h
      exact ⟨b, rfl, hlt, h.symm, by rw [← h, ByteArray.size_append, uintBytes_size _ _ h1 h4]⟩
    · simp at h

theorem framed_eq {n : Nat} {b : ByteArray} (h : b.size < 256 ^ n) :
    framed n (.ok b) = .ok (Tls.Spec.uintBytes n b.size ++ b) := by
  unfold framed; simp only [h, ite_true]

/-- `write_list`: a list's entries as a vector with a two-octet length. The first entry starts
after that length. -/
theorem list_spec {T : Type} {E : messages.Entry T} {enc : T → Except EncodeError ByteArray}
    (h : EntryOk E enc) (w : codec.Writer) (l : Slice T) (hw : WWf w) :
    messages.write_list E w l ⦃ x => Emit w (framed 2 (encAll enc l.val)) x ∧
      ∀ a, x.1 = .Ok a → a.val = w.len.val + 2 ⦄ := by
  unfold messages.write_list
  apply WP.spec_bind (start_spec w 2#usize hw (by simp) (by simp))
  rintro ⟨r1, w1, b1⟩ h1
  cases r1 with
  | Err o =>
    question
    refine ⟨fun e he => ?_, fun a ha => by simp at ha⟩
    obtain ⟨b, _, _, _, hs⟩ := framed_ok (by omega) (by omega) he
    have h1 : room w < 2 := h1
    omega
  | Ok a =>
    obtain ⟨ha, h1⟩ := h1
    simp only at ha h1
    have hl1 := h1.len hw
    have hr1 := h1.room hw
    rw [uintBytes_size _ _ (by simp) (by simp)] at hl1 hr1
    question
    simp only [codec.Writer.impl.len, bind_ok]
    apply WP.spec_bind (entries_spec h w1 l h1.wf)
    rintro ⟨r2, w2, b2⟩ ⟨h2, _⟩
    cases r2 with
    | Err o =>
      question
      refine ⟨fun e he => ?_, fun a ha => by simp at ha⟩
      obtain ⟨b, hb, _, _, hs⟩ := framed_ok (by omega) (by omega) he
      have h2 : room w1 < b.size := h2 b hb
      have hr1 : room w1 + 2 = room w := hr1
      omega
    | Ok u =>
      obtain ⟨b, hb, h2⟩ := h2
      question
      apply WP.spec_bind (end_spec w w2 a 2#usize ByteArray.empty b hw
        (by rw [ByteArray.empty_append]; exact h1.trans h2) (by rw [ha]; simp) (by simp) (by simp))
      rintro ⟨r3, w3, b3⟩ h3
      cases r3 with
      | Err o =>
        question
        refine ⟨fun e he => ?_, fun a ha => by simp at ha⟩
        obtain ⟨b', hb', hlt, _⟩ := framed_ok (by omega) (by omega) he
        rw [hb] at hb'
        simp only [Except.ok.injEq] at hb'
        exact absurd (hb' ▸ hlt) h3
      | Ok u3 =>
        obtain ⟨hlt, h3⟩ := h3
        question
        refine ⟨⟨_, by rw [hb]; exact framed_eq hlt, ?_⟩, fun a' ha' => ?_⟩
        · rw [ByteArray.empty_append] at h3; exact h3
        · simp only [core.result.Result.Ok.injEq] at ha'; rw [← ha']; exact hl1

/-- An extension of type `t` with `data`. -/
def extE (t : Nat) (data : Except EncodeError ByteArray) : Except EncodeError ByteArray :=
  cat (.ok (Tls.Spec.u16 t)) (framed 2 data)

theorem u16_size (v : Nat) : (Tls.Spec.u16 v).size = 2 := uintBytes_size 2 v (by omega) (by omega)

/-- `write_list_extension`: an extension whose data is one vector of `l`'s entries. -/
theorem list_extension_spec {T : Type} {E : messages.Entry T}
    {enc : T → Except EncodeError ByteArray} (h : EntryOk E enc) (w : codec.Writer) (t : Std.U16)
    (l : Slice T) (hw : WWf w) :
    messages.write_list_extension E w t l ⦃ x =>
      Emit w (extE t.val (framed 2 (encAll enc l.val))) x ∧
      ∀ a, x.1 = .Ok a → a.val = w.len.val + 6 ⦄ := by
  unfold messages.write_list_extension extE
  apply WP.spec_bind (u16_emit w t hw)
  rintro ⟨r0, w0, b0⟩ h0
  cases r0 with
  | Err o =>
    question
    refine ⟨fun e he => ?_, fun a ha => by simp at ha⟩
    obtain ⟨a, b, ha, _, _, hs⟩ := cat_ok he
    have := h0 _ ha
    have : room w < a.size := this
    omega
  | Ok u0 =>
  obtain ⟨e0, he0, h0⟩ := h0
  simp only [Except.ok.injEq] at he0
  subst he0
  have hl0 : w0.len.val = w.len.val + 2 := by have := h0.len hw; rwa [u16_size] at this
  have hr0 : room w0 + 2 = room w := by have := h0.room hw; rwa [u16_size] at this
  question
  apply WP.spec_bind (start_spec w0 2#usize h0.wf (by simp) (by simp))
  rintro ⟨r1, w1, b1⟩ h1
  cases r1 with
  | Err o =>
    question
    refine ⟨fun e he => ?_, fun a ha => by simp at ha⟩
    obtain ⟨a, b, ha, hb, _, hs⟩ := cat_ok he
    obtain ⟨c, _, _, _, hs2⟩ := framed_ok (by omega) (by omega) hb
    simp only [Except.ok.injEq] at ha
    rw [← ha, u16_size] at hs
    have h1 : room w0 < 2 := h1
    omega
  | Ok a =>
    obtain ⟨ha, h1⟩ := h1
    simp only at ha h1
    have hl1 : w1.len.val = w0.len.val + 2 := by
      have := h1.len h0.wf; rwa [uintBytes_size _ _ (by simp) (by simp)] at this
    have hr1 : room w1 + 2 = room w0 := by
      have := h1.room h0.wf; rwa [uintBytes_size _ _ (by simp) (by simp)] at this
    question
    apply WP.spec_bind (list_spec h w1 l h1.wf)
    rintro ⟨r2, w2, b2⟩ ⟨h2, hat⟩
    cases r2 with
    | Err o =>
      question
      refine ⟨fun e he => ?_, fun a ha => by simp at ha⟩
      obtain ⟨a, b, ha, hb, _, hs⟩ := cat_ok he
      obtain ⟨c, hc, _, _, hs2⟩ := framed_ok (by omega) (by omega) hb
      simp only [Except.ok.injEq] at ha
      rw [← ha, u16_size] at hs
      have h2 : room w1 < c.size := h2 c hc
      omega
    | Ok at_ =>
      obtain ⟨b, hb, h2⟩ := h2
      have hat := hat at_ rfl
      question
      apply WP.spec_bind (end_spec w w2 a 2#usize (Tls.Spec.u16 t.val) b hw
        (by rw [ByteArray.append_assoc]; exact h0.trans (h1.trans h2)) (by rw [ha, u16_size]; exact hl0)
        (by simp) (by simp))
      rintro ⟨r3, w3, b3⟩ h3
      cases r3 with
      | Err o =>
        question
        refine ⟨fun e he => ?_, fun a ha => by simp at ha⟩
        obtain ⟨_, c, _, hc, _, _⟩ := cat_ok he
        obtain ⟨b', hb', hlt, _⟩ := framed_ok (by omega) (by omega) hc
        rw [hb] at hb'
        simp only [Except.ok.injEq] at hb'
        exact absurd (hb' ▸ hlt) h3
      | Ok u3 =>
        obtain ⟨hlt, h3⟩ := h3
        question
        refine ⟨⟨_, by rw [hb, framed_eq (n := 2) hlt]; rfl, ?_⟩, fun a' ha' => ?_⟩
        · rw [ByteArray.append_assoc] at h3; exact h3
        · simp only [core.result.Result.Ok.injEq] at ha'; rw [← ha']; omega

/-! ## A run of calls on one writer -/

theorem spec_left {α : Type} {m : Result α} {P Q : α → Prop} (h : m ⦃ x => P x ∧ Q x ⦄) :
    m ⦃ P ⦄ := WP.spec_mono h fun _ hx => hx.1


/-- A continuation that returns an error it is given. -/
def Passes {α β : Type} (K : Ret α → Result (Ret β)) : Prop :=
  ∀ o w b, ∃ o' w' b', K (.Err o, w, b) = ok (.Err o', w', b')

/-- A property that says nothing of an error. -/
def OnOk {β : Type} (Q : Ret β → Prop) : Prop := ∀ o w b, Q (.Err o, w, b)

/-- A call, and the rest of the function after it: `q` is written and `T` is the whole. -/
theorem tot_step {α β : Type} {m : Result (Ret α)} {K : Ret α → Result (Ret β)}
    {w0 w : codec.Writer} {q : ByteArray} {E T : Except EncodeError ByteArray} {Q : Ret β → Prop}
    {R : Ret α → Prop} (hw : WWf w0) (hst : St w0 q w) (hm : m ⦃ x => Emit w E x ∧ R x ⦄)
    (hT : ∀ e, T = .ok e → ∃ e1, E = .ok e1 ∧ q.size + e1.size ≤ e.size)
    (herr : Passes K) (hQ : OnOk Q)
    (hok : ∀ a w1 b1 e1, E = .ok e1 → St w0 (q ++ e1) w1 → R (.Ok a, w1, b1) →
      K (.Ok a, w1, b1) ⦃ x => Emit w0 T x ∧ Q x ⦄) :
    Std.bind m K ⦃ x => Emit w0 T x ∧ Q x ⦄ := by
  apply WP.spec_bind hm
  rintro ⟨r, w1, b1⟩ ⟨h, hR⟩
  cases r with
  | Ok a =>
    obtain ⟨e1, he1, h1⟩ := h
    exact hok a w1 b1 e1 he1 (hst.trans h1) hR
  | Err o =>
    obtain ⟨o', w', b', hK⟩ := herr o w1 b1
    rw [hK, WP.spec_ok]
    refine ⟨fun e he => ?_, hQ _ _ _⟩
    obtain ⟨e1, he1, hle⟩ := hT e he
    have h1 : room w < e1.size := h e1 he1
    have h2 := hst.room hw
    omega

/-- `start_vector`, and the rest of the function after it. -/
theorem tot_start {β : Type} {K : Ret Std.Usize → Result (Ret β)} {w0 w : codec.Writer}
    {n : Std.Usize} {q : ByteArray} {T : Except EncodeError ByteArray} {Q : Ret β → Prop}
    (hw : WWf w0) (hst : St w0 q w) (h1 : 1 ≤ n.val) (h4 : n.val ≤ 4)
    (hT : ∀ e, T = .ok e → q.size + n.val ≤ e.size) (herr : Passes K) (hQ : OnOk Q)
    (hok : ∀ a w1 b1, a.val = w0.len.val + q.size → St w0 (q ++ Tls.Spec.uintBytes n.val 0) w1 →
      K (.Ok a, w1, b1) ⦃ x => Emit w0 T x ∧ Q x ⦄) :
    Std.bind (codec.Writer.start_vector w n) K ⦃ x => Emit w0 T x ∧ Q x ⦄ := by
  apply WP.spec_bind (start_spec w n hst.wf h1 h4)
  rintro ⟨r, w1, b1⟩ h
  cases r with
  | Ok a =>
    obtain ⟨ha, hs⟩ := h
    exact hok a w1 b1 (by rw [show a = w.len from ha]; exact hst.len hw) (hst.trans hs)
  | Err o =>
    obtain ⟨o', w', b', hK⟩ := herr o w1 b1
    rw [hK, WP.spec_ok]
    refine ⟨fun e he => ?_, hQ _ _ _⟩
    have h1 : room w < n.val := h
    have := hT e he
    have := hst.room hw
    omega

/-- `end_vector`, and the rest of the function after it. -/
theorem tot_end {β : Type} {K : Ret Unit → Result (Ret β)} {w0 w : codec.Writer}
    {a n : Std.Usize} {q b p : ByteArray} {T : Except EncodeError ByteArray} {Q : Ret β → Prop}
    (hw : WWf w0) (hst : St w0 p w) (hp : p = q ++ Tls.Spec.uintBytes n.val 0 ++ b)
    (ha : a.val = w0.len.val + q.size) (h1 : 1 ≤ n.val) (h4 : n.val < 4)
    (hT : ∀ e, T = .ok e → b.size < 256 ^ n.val) (herr : Passes K) (hQ : OnOk Q)
    (hok : ∀ u w1 b1, b.size < 256 ^ n.val → St w0 (q ++ Tls.Spec.uintBytes n.val b.size ++ b) w1 →
      K (.Ok u, w1, b1) ⦃ x => Emit w0 T x ∧ Q x ⦄) :
    Std.bind (codec.Writer.end_vector w a n) K ⦃ x => Emit w0 T x ∧ Q x ⦄ := by
  subst hp
  apply WP.spec_bind (end_spec w0 w a n q b hw hst ha h1 h4)
  rintro ⟨r, w1, b1⟩ h
  cases r with
  | Ok u => exact hok u w1 b1 h.1 h.2
  | Err o =>
    obtain ⟨o', w', b', hK⟩ := herr o w1 b1
    rw [hK, WP.spec_ok]
    exact ⟨fun e he => absurd (hT e he) h, hQ _ _ _⟩

/-- Adds nothing to a call's specification. -/
theorem also {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : m ⦃ x => P x ∧ True ⦄ :=
  WP.spec_mono h fun _ hx => ⟨hx, trivial⟩

macro "passes" : tactic => `(tactic| (intro o w b; question; exact ⟨_, _, _, rfl⟩))

/-- RFC 6066's "server_name" with one `host_name(0)`. -/
def serverNameE (n : ByteArray) : Except EncodeError ByteArray :=
  extE 0 (framed 2 (cat (.ok (Tls.Spec.u8 0)) (framed 2 (.ok n))))

theorem u8_size (v : Nat) : (Tls.Spec.u8 v).size = 1 := uintBytes_size 1 v (by omega) (by omega)

theorem server_name_spec (w : codec.Writer) (n : Option (Slice Std.U8)) (hw : WWf w) :
    messages.write_server_name w n ⦃ x => Emit w (match n with
      | none => .ok ByteArray.empty
      | some s => serverNameE (bs s.val)) x ∧ True ⦄ := by
  unfold messages.write_server_name
  cases n with
  | none => simp only [WP.spec_ok]; exact ⟨⟨_, rfl, St.refl hw⟩, trivial⟩
  | some s =>
    have h0 : messages.extension_type.SERVER_NAME.val = 0 := by
      simp [messages.extension_type.SERVER_NAME]
    have hi : ∀ e, serverNameE (bs s.val) = .ok e → e.size = 9 + (bs s.val).size ∧
        (bs s.val).size < 256 ^ 2 ∧ 3 + (bs s.val).size < 256 ^ 2 ∧ 5 + (bs s.val).size < 256 ^ 2 := by
      intro e he
      unfold serverNameE extE at he
      obtain ⟨_, _, ha, hb, _, hs⟩ := cat_ok he
      obtain ⟨_, hb2, hl2, _, hs2⟩ := framed_ok (by omega) (by omega) hb
      obtain ⟨_, hb3, hl3, _, hs3⟩ := framed_ok (by omega) (by omega) hb2
      obtain ⟨_, _, ha4, hb4, _, hs4⟩ := cat_ok hb3
      obtain ⟨_, hb5, hl5, _, hs5⟩ := framed_ok (by omega) (by omega) hb4
      rw [← ok_inj ha] at hs; rw [← ok_inj ha4] at hs4; rw [← ok_inj hb5] at hs5 hl5
      rw [u16_size] at hs
      rw [u8_size] at hs4
      omega
    simp only
    refine tot_step (q := ByteArray.empty) hw (St.refl hw) (also (u16_emit w _ hw)) ?_ (by passes)
      (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he; exact ⟨_, rfl, by rw [u16_size]; simp; omega⟩
    rintro _ w1 _ e1 h1 hs1 -
    simp only [Except.ok.injEq] at h1; subst h1
    rw [ByteArray.empty_append] at hs1
    question
    refine tot_start hw hs1 (by simp) (by simp) ?_ (by passes) (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he; rw [u16_size]; simp; omega
    intro a w2 _ ha hs2
    rw [u16_size] at ha
    question
    have z2 := uintBytes_size (2#usize).val 0 (by simp) (by simp)
    refine tot_start hw hs2 (by simp) (by simp) ?_ (by passes) (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he; rw [ByteArray.size_append, u16_size, z2]; simp; omega
    intro a' w3 _ ha' hs3
    rw [ByteArray.size_append, u16_size, z2] at ha'
    question
    refine tot_step hw hs3 (also (u8_emit w3 _ hs3.wf)) ?_ (by passes) (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he
      exact ⟨_, rfl, by simp only [ByteArray.size_append, u16_size, z2, u8_size]; simp; omega⟩
    rintro _ w4 _ e4 h4 hs4 -
    rw [← ok_inj h4] at hs4
    question
    refine tot_step hw hs4 (also (vector_emit w4 _ s hs4.wf (by simp) (by simp))) ?_ (by passes)
      (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he
      refine ⟨_, framed_eq this.2.1, ?_⟩
      simp only [ByteArray.size_append, u16_size, z2, u8_size]
      rw [uintBytes_size _ _ (by simp) (by simp)]; simp at this ⊢; omega
    rintro _ w5 _ e5 h5 hs5 -
    obtain ⟨_, hb5, hl5, rfl, hz5⟩ := framed_ok (by simp) (by simp) h5
    rw [← ok_inj hb5] at hs5 hl5 hz5
    question
    refine tot_end (q := Tls.Spec.u16 0 ++ Tls.Spec.uintBytes 2 0)
      (b := Tls.Spec.u8 0 ++ (Tls.Spec.uintBytes 2 (bs s.val).size ++ bs s.val)) hw hs5
      (by rw [h0]; simp only [ByteArray.append_assoc]; rfl)
      (by rw [ha', ByteArray.size_append, u16_size, show (Tls.Spec.uintBytes 2 0).size = 2 from z2]; rfl) (by simp) (by simp) ?_ (by passes)
      (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he
      rw [ByteArray.size_append, u8_size, show (Tls.Spec.uintBytes 2 (bs s.val).size ++ bs s.val).size
        = 2 + (bs s.val).size from hz5]
      simp at this ⊢; omega
    intro _ w6 _ hl6 hs6
    question
    have z6 := uintBytes_size 2 (Tls.Spec.u8 0 ++ (Tls.Spec.uintBytes 2 (bs s.val).size ++
      bs s.val)).size (by omega) (by omega)
    refine tot_end (q := Tls.Spec.u16 0)
      (b := Tls.Spec.uintBytes 2 (Tls.Spec.u8 0 ++ (Tls.Spec.uintBytes 2 (bs s.val).size ++
        bs s.val)).size ++ (Tls.Spec.u8 0 ++ (Tls.Spec.uintBytes 2 (bs s.val).size ++ bs s.val)))
      hw hs6 (by simp only [ByteArray.append_assoc]; rfl)
      (by rw [ha, u16_size]) (by simp) (by simp) ?_ (by passes) (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he
      rw [ByteArray.size_append, z6, ByteArray.size_append, u8_size,
        show (Tls.Spec.uintBytes 2 (bs s.val).size ++ bs s.val).size = 2 + (bs s.val).size from hz5]
      simp at this ⊢; omega
    intro _ w7 _ hl7 hs7
    question
    refine ⟨⟨_, ?_, hs7⟩, trivial⟩
    unfold serverNameE extE
    rw [framed_eq (n := 2) hl5]
    simp only [cat]
    rw [framed_eq (n := 2) hl6]
    rw [framed_eq (n := 2) hl7]
    simp only [ByteArray.append_assoc]
    rfl

/-- Section 4.3.2's "cookie". -/
def cookieE (c : ByteArray) : Except EncodeError ByteArray := extE 44 (framed 2 (.ok c))

theorem cookie_spec (w : codec.Writer) (n : Option (Slice Std.U8)) (hw : WWf w) :
    messages.write_cookie w n ⦃ x => Emit w (match n with
      | none => .ok ByteArray.empty
      | some s => cookieE (bs s.val)) x ∧ True ⦄ := by
  unfold messages.write_cookie
  cases n with
  | none => simp only [WP.spec_ok]; exact ⟨⟨_, rfl, St.refl hw⟩, trivial⟩
  | some s =>
    have h0 : messages.extension_type.COOKIE.val = 44 := by
      simp [messages.extension_type.COOKIE]
    have hi : ∀ e, cookieE (bs s.val) = .ok e → e.size = 6 + (bs s.val).size ∧
        (bs s.val).size < 256 ^ 2 ∧ 2 + (bs s.val).size < 256 ^ 2 := by
      intro e he
      unfold cookieE extE at he
      obtain ⟨_, _, ha, hb, _, hs⟩ := cat_ok he
      obtain ⟨_, hb2, hl2, _, hs2⟩ := framed_ok (by omega) (by omega) hb
      obtain ⟨_, hb3, hl3, _, hs3⟩ := framed_ok (by omega) (by omega) hb2
      rw [← ok_inj ha] at hs; rw [← ok_inj hb3] at hs3 hl3
      rw [u16_size] at hs
      omega
    simp only
    refine tot_step (q := ByteArray.empty) hw (St.refl hw) (also (u16_emit w _ hw)) ?_ (by passes)
      (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he; exact ⟨_, rfl, by rw [u16_size]; simp; omega⟩
    rintro _ w1 _ e1 h1 hs1 -
    rw [← ok_inj h1, ByteArray.empty_append] at hs1
    question
    have z2 := uintBytes_size (2#usize).val 0 (by simp) (by simp)
    refine tot_start hw hs1 (by simp) (by simp) ?_ (by passes) (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he; rw [u16_size]; simp; omega
    intro a w2 _ ha hs2
    rw [u16_size] at ha
    question
    refine tot_step hw hs2 (also (vector_emit w2 _ s hs2.wf (by simp) (by simp))) ?_ (by passes)
      (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he
      refine ⟨_, framed_eq this.2.1, ?_⟩
      simp only [ByteArray.size_append, u16_size, z2]
      rw [uintBytes_size _ _ (by simp) (by simp)]; simp at this ⊢; omega
    rintro _ w3 _ e3 h3 hs3 -
    obtain ⟨_, hb3, hl3, rfl, hz3⟩ := framed_ok (by simp) (by simp) h3
    rw [← ok_inj hb3] at hs3 hl3 hz3
    question
    refine tot_end (q := Tls.Spec.u16 44)
      (b := Tls.Spec.uintBytes 2 (bs s.val).size ++ bs s.val) hw hs3
      (by rw [h0]; simp only [ByteArray.append_assoc]; rfl)
      (by rw [ha, u16_size]) (by simp) (by simp) ?_ (by passes) (fun _ _ _ => trivial) ?_
    · intro e he; have := hi e he
      rw [show (Tls.Spec.uintBytes 2 (bs s.val).size ++ bs s.val).size = 2 + (bs s.val).size from hz3]
      simp at this ⊢; omega
    intro _ w4 _ hl4 hs4
    question
    refine ⟨⟨_, ?_, hs4⟩, trivial⟩
    unfold cookieE extE
    rw [framed_eq (n := 2) hl3, framed_eq (n := 2) hl4]
    simp only [cat, ByteArray.append_assoc]
    rfl

/-! ## The entries of each list -/

theorem u16_entry : EntryOk U16.Insts.Tls_clientMessagesEntry
    (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) where
  emit := by
    intro t w hw
    show U16.Insts.Tls_clientMessagesEntry.write t w ⦃ _ ⦄
    unfold U16.Insts.Tls_clientMessagesEntry.write
    apply WP.spec_bind (u16_emit w t hw)
    rintro ⟨r, w1, b1⟩ h
    question
    exact h
  back := by
    intro t w
    show BackR (U16.Insts.Tls_clientMessagesEntry.write t w)
    unfold U16.Insts.Tls_clientMessagesEntry.write
    backs

/-- RFC 7301's `ProtocolName`. -/
theorem name_entry : EntryOk Shared0SliceU8.Insts.Tls_clientMessagesEntry
    (fun s : Slice Std.U8 => framed 1 (.ok (bs s.val))) where
  emit := by
    intro t w hw
    show Shared0SliceU8.Insts.Tls_clientMessagesEntry.write t w ⦃ _ ⦄
    unfold Shared0SliceU8.Insts.Tls_clientMessagesEntry.write
    apply WP.spec_bind (vector_emit w 1#usize t hw (by simp) (by simp))
    rintro ⟨r, w1, b1⟩ h
    question
    exact h
  back := by
    intro t w
    show BackR (Shared0SliceU8.Insts.Tls_clientMessagesEntry.write t w)
    unfold Shared0SliceU8.Insts.Tls_clientMessagesEntry.write
    backs

/-- Section 4.3.8's `KeyShareEntry`. -/
def shareE (k : messages.KeyShareEntry) : Except EncodeError ByteArray :=
  cat (.ok (Tls.Spec.u16 k.group.val)) (framed 2 (.ok (bs k.key_exchange.val)))

theorem share_entry : EntryOk messages.KeyShareEntry.Insts.Tls_clientMessagesEntry shareE where
  emit := by
    intro k w hw
    show messages.KeyShareEntry.Insts.Tls_clientMessagesEntry.write k w ⦃ _ ⦄
    unfold messages.KeyShareEntry.Insts.Tls_clientMessagesEntry.write
    refine spec_left (Q := fun _ => True) ?_
    refine tot_step (q := ByteArray.empty) hw (St.refl hw) (also (u16_emit w _ hw)) ?_ (by passes)
      (Q := fun _ => True) (fun _ _ _ => trivial) ?_
    · intro e he
      obtain ⟨_, _, ha, _, _, hs⟩ := cat_ok he
      exact ⟨_, ha, by simp; omega⟩
    rintro _ w1 _ e1 h1 hs1 -
    rw [ByteArray.empty_append] at hs1
    question
    refine tot_step hw hs1 (also (vector_emit w1 _ k.key_exchange hs1.wf (by simp) (by simp))) ?_
      (by passes) (fun _ _ _ => trivial) ?_
    · intro e he
      obtain ⟨_, b, ha, hb, _, hs⟩ := cat_ok he
      rw [ha] at h1
      exact ⟨b, hb, by rw [← ok_inj h1]; omega⟩
    rintro _ w2 _ e2 h2 hs2 -
    question
    exact ⟨⟨_, by unfold shareE; rw [h1, show framed 2 _ = _ from h2]; rfl, hs2⟩, trivial⟩
  back := by
    intro k w
    show BackR (messages.KeyShareEntry.Insts.Tls_clientMessagesEntry.write k w)
    unfold messages.KeyShareEntry.Insts.Tls_clientMessagesEntry.write
    backs

/-! ## A message as a chain of parts -/

/-- With `q` written and `E` still to write, the whole `T` is no shorter than the two. -/
def Within (T : Except EncodeError ByteArray) (q : ByteArray) (E : Except EncodeError ByteArray) :
    Prop := ∀ e, T = .ok e → ∃ b, E = .ok b ∧ q.size + b.size ≤ e.size

theorem Within.all (T : Except EncodeError ByteArray) : Within T ByteArray.empty T :=
  fun e he => ⟨e, he, by simp⟩

/-- The next part, and the rest of the function after it. -/
theorem tot_cat {α β : Type} {m : Result (Ret α)} {K : Ret α → Result (Ret β)}
    {w0 w : codec.Writer} {q : ByteArray} {E R T : Except EncodeError ByteArray} {Q : Ret β → Prop}
    {P : Ret α → Prop} (hw : WWf w0) (hst : St w0 q w) (hT : Within T q (cat E R))
    (hm : m ⦃ x => Emit w E x ∧ P x ⦄) (herr : Passes K) (hQ : OnOk Q)
    (hok : ∀ a w1 b1 e1, E = .ok e1 → St w0 (q ++ e1) w1 → Within T (q ++ e1) R →
      P (.Ok a, w1, b1) → K (.Ok a, w1, b1) ⦃ x => Emit w0 T x ∧ Q x ⦄) :
    Std.bind m K ⦃ x => Emit w0 T x ∧ Q x ⦄ := by
  refine tot_step hw hst hm ?_ herr hQ ?_
  · intro e he
    obtain ⟨b, hb, hle⟩ := hT e he
    obtain ⟨a, c, ha, _, _, hs⟩ := cat_ok hb
    exact ⟨a, ha, by omega⟩
  · intro a w1 b1 e1 he1 h1 hP
    refine hok a w1 b1 e1 he1 h1 ?_ hP
    intro e he
    obtain ⟨b, hb, hle⟩ := hT e he
    obtain ⟨a', c, ha, hc, _, hs⟩ := cat_ok hb
    rw [he1] at ha
    rw [← ok_inj ha] at hs
    exact ⟨c, hc, by rw [ByteArray.size_append]; omega⟩

/-- The start of a framed part that ends the message, and the rest of the function. -/
theorem tot_frame {β : Type} {K : Ret Std.Usize → Result (Ret β)} {w0 w : codec.Writer}
    {n : Std.Usize} {q : ByteArray} {E T : Except EncodeError ByteArray} {Q : Ret β → Prop}
    (hw : WWf w0) (hst : St w0 q w) (h1 : 1 ≤ n.val) (h4 : n.val ≤ 4)
    (hT : Within T q (framed n.val E)) (herr : Passes K) (hQ : OnOk Q)
    (hok : ∀ a w1 b1, a.val = w0.len.val + q.size → St w0 (q ++ Tls.Spec.uintBytes n.val 0) w1 →
      Within T (q ++ Tls.Spec.uintBytes n.val 0) E →
      K (.Ok a, w1, b1) ⦃ x => Emit w0 T x ∧ Q x ⦄) :
    Std.bind (codec.Writer.start_vector w n) K ⦃ x => Emit w0 T x ∧ Q x ⦄ := by
  refine tot_start hw hst h1 h4 ?_ herr hQ fun a w1 b1 ha h => hok a w1 b1 ha h ?_
  · intro e he
    obtain ⟨b, hb, hle⟩ := hT e he
    obtain ⟨c, _, _, _, hs⟩ := framed_ok h1 h4 hb
    omega
  · intro e he
    obtain ⟨b, hb, hle⟩ := hT e he
    obtain ⟨c, hc, _, _, hs⟩ := framed_ok h1 h4 hb
    exact ⟨c, hc, by rw [ByteArray.size_append, uintBytes_size _ _ h1 h4]; omega⟩

/-- `core::slice::is_empty`. -/
theorem is_empty_ok {T : Type} (s : Slice T) :
    core.slice.Slice.is_empty s = ok (decide (s.val = [])) := by
  simp only [core.slice.Slice.is_empty]
  congr 1
  cases h : s.val <;> simp [h, Slice.length]

/-- The parts of a ClientHello's extension block, in the order they are written. -/
def nameE (n : Option (Slice Std.U8)) : Except EncodeError ByteArray :=
  match n with
  | none => .ok ByteArray.empty
  | some s => serverNameE (bs s.val)

def cookiePartE (n : Option (Slice Std.U8)) : Except EncodeError ByteArray :=
  match n with
  | none => .ok ByteArray.empty
  | some s => cookieE (bs s.val)

def codesE (t : Nat) (l : Slice Std.U16) : Except EncodeError ByteArray :=
  extE t (framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) l.val))

def alpnPartE (l : Slice (Slice Std.U8)) : Except EncodeError ByteArray :=
  if l.val = [] then .ok ByteArray.empty
  else extE 16 (framed 2 (encAll (fun s : Slice Std.U8 => framed 1 (.ok (bs s.val))) l.val))

def sharesE (l : Slice messages.KeyShareEntry) : Except EncodeError ByteArray :=
  extE 51 (framed 2 (encAll shareE l.val))

def blockE (f : messages.ClientHelloFields) : Except EncodeError ByteArray :=
  cat (nameE f.server_name) (cat (.ok (Tls.Spec.u16 43)) (cat (.ok (Tls.Spec.u16 3))
    (cat (.ok (Tls.Spec.u8 2)) (cat (.ok (Tls.Spec.u16 0x0304)) (cat (codesE 10 f.groups)
      (cat (sharesE f.key_shares) (cat (codesE 13 f.signature_schemes)
        (cat (alpnPartE f.alpn) (cat (cookiePartE f.cookie) (.ok ByteArray.empty))))))))))

/-- What precedes the first `KeyShareEntry` in the extension block. -/
def beforeShares (f : messages.ClientHelloFields) (p : ByteArray) : Prop :=
  ∃ a b, nameE f.server_name = .ok a ∧ codesE 10 f.groups = .ok b ∧
    p = a ++ Tls.Spec.u16 43 ++ Tls.Spec.u16 3 ++ Tls.Spec.u8 2 ++ Tls.Spec.u16 0x0304 ++ b

theorem extensions_spec (w : codec.Writer) (f : messages.ClientHelloFields) (hw : WWf w) :
    messages.write_extensions w f ⦃ x => Emit w (blockE f) x ∧ ∀ a, x.1 = .Ok a →
      ∃ p, beforeShares f p ∧ a.val = w.len.val + p.size + 6 ⦄ := by
  have hQ : OnOk (fun x : Ret Std.Usize => ∀ a, x.1 = .Ok a →
      ∃ p, beforeShares f p ∧ a.val = w.len.val + p.size + 6) := by
    intro o w b a ha; simp at ha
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
  unfold messages.write_extensions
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
  refine tot_cat hw s5 i5 (by unfold codesE; rw [← t2]; exact list_extension_spec u16_entry w5 _ f.groups s5.wf) (by passes) hQ ?_
  rintro _ w6 _ e6 h6 s6 i6 -
  question
  refine tot_cat hw s6 i6 (by unfold sharesE; rw [← t3]; exact list_extension_spec share_entry w6 _ f.key_shares s6.wf) (by passes) hQ ?_
  intro a w7 _ e7 h7 s7 i7 ha
  have hat : ∃ p, beforeShares f p ∧ a.val = w.len.val + p.size + 6 := by
    refine ⟨_, ⟨e1, e6, h1, h6, rfl⟩, ?_⟩
    rw [ha a rfl, s6.len hw, ← ok_inj h2, ← ok_inj h3, ← ok_inj h4, ← ok_inj h5]
  question
  refine tot_cat hw s7 i7 (by unfold codesE; rw [← t4]; exact list_extension_spec u16_entry w7 _ f.signature_schemes s7.wf) (by passes) hQ ?_
  rintro _ w8 _ e8 h8 s8 i8 -
  question
  rw [is_empty_ok]
  simp only [bind_ok]
  have fin : ∀ {w9 : codec.Writer} {b : codec.Writer → codec.Writer} {q : ByteArray},
      St w q w9 → blockE f = .ok q →
      Emit w (blockE f) (.Ok a, w9, b) ∧ ∀ a', (core.result.Result.Ok a :
        core.result.Result Std.Usize codec.Overflow) = .Ok a' →
        ∃ p, beforeShares f p ∧ a'.val = w.len.val + p.size + 6 := by
    intro w9 b q hs hb
    exact ⟨⟨_, hb, hs⟩, fun a' ha' => by
      simp only [core.result.Result.Ok.injEq] at ha'; rw [← ha']; exact hat⟩
  by_cases he : f.alpn.val = []
  · rw [ite_of_pos (by simp [he])]
    have ha9 : alpnPartE f.alpn = .ok ByteArray.empty := by unfold alpnPartE; rw [ite_of_pos he]
    have i9 : Within (blockE f) (e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8)
        (cat (cookiePartE f.cookie) (.ok ByteArray.empty)) := by
      intro e h
      obtain ⟨b, hb, hle⟩ := i8 e h
      obtain ⟨x, c, hx, hc, _, hz⟩ := cat_ok hb
      exact ⟨c, hc, by omega⟩
    refine tot_cat hw s8 i9 (cookie_spec w8 f.cookie s8.wf) (by passes) hQ ?_
    rintro _ w9 _ e9 h9 s9 - -
    question
    refine fin s9 ?_
    unfold blockE
    have h9 : cookiePartE f.cookie = _ := h9
    rw [h1, h6, h7, h8, ha9, h9, ← ok_inj h2, ← ok_inj h3, ← ok_inj h4, ← ok_inj h5]
    simp only [cat, ByteArray.append_assoc, ByteArray.empty_append, ByteArray.append_empty]
  · rw [ite_of_neg (by simp [he])]
    refine tot_cat hw s8 i8 (P := fun x => ∀ a, x.1 = .Ok a → a.val = w8.len.val + 6)
      (by unfold alpnPartE; rw [ite_of_neg he, ← t5]
          exact list_extension_spec name_entry w8 _ f.alpn s8.wf) (by passes) hQ ?_
    rintro _ w9 _ e9 h9 s9 i9 -
    question
    refine tot_cat hw s9 i9 (cookie_spec w9 f.cookie s9.wf) (by passes) hQ ?_
    rintro _ w10 _ e10 h10 s10 - -
    question
    refine fin s10 ?_
    unfold blockE
    have h10 : cookiePartE f.cookie = _ := h10
    rw [h1, h6, h7, h8, h9, h10, ← ok_inj h2, ← ok_inj h3, ← ok_inj h4, ← ok_inj h5]
    simp only [cat, ByteArray.append_assoc, ByteArray.append_empty]

/-! ## The ClientHello -/

theorem bytes_array_emit {n : Std.Usize} (w : codec.Writer) (a : Array Std.U8 n) (hw : WWf w) :
    codec.Writer.bytes w (Array.to_slice a) ⦃ x => Emit w (.ok (bs a.val)) x ⦄ := by
  have h := bytes_emit w (Array.to_slice a) hw
  rwa [show (Array.to_slice a).val = a.val from by simp [Array.to_slice]] at h

theorem vector_array_emit {n : Std.Usize} (w : codec.Writer) (a : Array Std.U8 n) (hw : WWf w) :
    codec.Writer.vector w 1#usize (Array.to_slice a) ⦃ x =>
      Emit w (framed 1 (.ok (bs a.val))) x ⦄ := by
  have h := vector_emit w 1#usize (Array.to_slice a) hw (by simp) (by simp)
  rwa [show (Array.to_slice a).val = a.val from by simp [Array.to_slice]] at h

/-- The handshake message `encode_client_hello` writes. -/
def helloE (f : messages.ClientHelloFields) : Except EncodeError ByteArray :=
  cat (.ok (Tls.Spec.u8 1)) (framed 3 (cat (.ok (Tls.Spec.u16 0x0303))
    (cat (.ok (bs f.random.val)) (cat (framed 1 (.ok (bs f.session_id.val)))
      (cat (framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) f.cipher_suites.val))
        (cat (framed 1 (.ok (Tls.Spec.u8 0))) (framed 2 (blockE f))))))))

/-- What precedes the first `KeyShareEntry` in the handshake message, up to the two lengths
filled afterwards. -/
def SharesAt (f : messages.ClientHelloFields) (n : Nat) : Prop :=
  ∃ p c, beforeShares f p ∧
    framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) f.cipher_suites.val) = .ok c ∧
    n = 71 + c.size + 2 + 2 + p.size + 6

set_option maxHeartbeats 1000000 in
theorem encode_client_hello_spec (w : codec.Writer) (f : messages.ClientHelloFields)
    (hw : WWf w) :
    messages.encode_client_hello w f ⦃ x => Emit w (helloE f) x ∧ ∀ a, x.1 = .Ok a →
      ∃ n, SharesAt f n ∧ a.val = w.len.val + n ⦄ := by
  have hQ : OnOk (fun x : Ret Std.Usize => ∀ a, x.1 = .Ok a →
      ∃ n, SharesAt f n ∧ a.val = w.len.val + n) := by
    intro o w b a ha; simp at ha
  have t1 : messages.handshake_type.CLIENT_HELLO.val = 1 := by
    simp [messages.handshake_type.CLIENT_HELLO]
  have t2 : messages.TLS12.val = 0x0303 := by simp [messages.TLS12]
  unfold messages.encode_client_hello
  have z1 : bs (Array.make 1#usize [0#u8]).val = Tls.Spec.u8 0 := by
    show bs [0#u8] = _
    apply bs_eq_of_data; simp [w8, Tls.Spec.u8, Tls.Spec.uintBytes]
  have zr : (bs f.random.val).size = 32 := by simp
  have zs : (bs f.session_id.val).size = 32 := by simp
  refine tot_cat hw (St.refl hw) (Within.all _) (also (by rw [← t1]; exact u8_emit w _ hw))
    (by passes) hQ ?_
  rintro _ w1 _ e1 h1 s1 i1 -
  rw [ByteArray.empty_append] at s1 i1
  question
  have n3 : (3#usize).val = 3 := by simp
  have n2 : (2#usize).val = 2 := by simp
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
  refine tot_cat hw s5 i5 (list_spec u16_entry w5 f.cipher_suites s5.wf) (by passes) hQ ?_
  rintro _ w6 _ e6 h6 s6 i6 -
  question
  refine tot_cat hw s6 i6 (also (by rw [← z1]; exact vector_array_emit w6 (Array.make 1#usize [0#u8]) s6.wf))
    (by passes) hQ ?_
  rintro _ w7 _ e7 h7 s7 i7 -
  question
  refine tot_frame hw s7 (by simp) (by simp) (by rw [n2]; exact i7) (by passes) hQ ?_
  intro a' w8 _ ha' s8 i8
  question
  refine tot_step hw s8 (extensions_spec w8 f s8.wf) i8 (by passes) hQ ?_
  intro at_ w9 _ e9 h9 s9 hat
  question
  have hH : helloE f = cat (.ok e1) (framed 3 (cat (.ok (e3 ++ e4 ++ e5 ++ e6 ++ e7))
      (framed 2 (.ok e9)))) := by
    unfold helloE
    rw [h5, h6, h7, h9, ← ok_inj h1, ← ok_inj h3, ← ok_inj h4]
    cases framed 2 (.ok e9) <;> simp [cat, ByteArray.append_assoc]
  have z2 : (Tls.Spec.uintBytes (2#usize).val 0).size = 2 := uintBytes_size _ 0 (by simp) (by simp)
  have z3 : (Tls.Spec.uintBytes (3#usize).val 0).size = 3 := uintBytes_size _ 0 (by simp) (by simp)
  refine tot_end (q := e1 ++ Tls.Spec.uintBytes (3#usize).val 0 ++ (e3 ++ e4 ++ e5 ++ e6 ++ e7))
    (b := e9) hw s9 (by simp only [ByteArray.append_assoc])
    (by rw [ha']; simp only [ByteArray.size_append]; omega) (by simp) (by simp) ?_ (by passes) hQ ?_
  · intro e he
    rw [hH] at he
    obtain ⟨_, _, _, hb, _⟩ := cat_ok he
    obtain ⟨_, hb, _⟩ := framed_ok (by omega) (by omega) hb
    obtain ⟨_, _, _, hb, _⟩ := cat_ok hb
    obtain ⟨_, hb, hl, _⟩ := framed_ok (by omega) (by omega) hb
    rw [← ok_inj hb] at hl; exact hl
  intro _ w10 _ l10 s10
  question
  have hF : framed 2 (.ok e9) = .ok (Tls.Spec.uintBytes 2 e9.size ++ e9) := framed_eq (n := 2) l10
  refine tot_end (q := e1) (b := e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ (Tls.Spec.uintBytes 2 e9.size ++ e9))
    hw s10 (by simp only [ByteArray.append_assoc]; rfl) ha (by simp) (by simp) ?_ (by passes) hQ ?_
  · intro e he
    rw [hH, hF] at he
    obtain ⟨_, _, _, hb, _⟩ := cat_ok he
    obtain ⟨_, hb, hl, _⟩ := framed_ok (by omega) (by omega) hb
    simp only [cat] at hb
    rw [← ok_inj hb] at hl; exact hl
  intro _ w11 _ l11 s11
  question
  refine ⟨⟨_, ?_, s11⟩, ?_⟩
  · rw [hH, hF]
    simp only [cat]
    rw [framed_eq (n := 3) l11]
    simp only [ByteArray.append_assoc]
    rfl
  · intro a'' hE
    simp only [core.result.Result.Ok.injEq] at hE
    obtain ⟨p, hp, hpa⟩ := hat at_ rfl
    refine ⟨_, ⟨p, e6, hp, h6, rfl⟩, ?_⟩
    obtain ⟨_, hb5, _, _, q5⟩ := framed_ok (by simp) (by simp) h5
    obtain ⟨_, hb7, _, _, q7⟩ := framed_ok (by simp) (by simp) h7
    have l8 := s8.len hw
    have c1 := congrArg ByteArray.size (ok_inj h1)
    have c3 := congrArg ByteArray.size (ok_inj h3)
    have c4 := congrArg ByteArray.size (ok_inj h4)
    have c5 := congrArg ByteArray.size (ok_inj hb5)
    have c7 := congrArg ByteArray.size (ok_inj hb7)
    rw [u8_size] at c1 c7
    rw [u16_size] at c3
    simp only [ByteArray.size_append] at l8
    have q5 : e5.size = 1 + _ := q5
    have q7 : e7.size = 1 + _ := q7
    rw [← hE, hpa, l8]
    omega

/-! ## The specification's ClientHello -/

theorem foldl_app (l : List ByteArray) (a : ByteArray) :
    l.foldl (· ++ ·) a = a ++ l.foldl (· ++ ·) ByteArray.empty := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a ++ x), ih (ByteArray.empty ++ x), ByteArray.empty_append, ByteArray.append_assoc]

theorem concatAll_cons (x : ByteArray) (xs : List ByteArray) :
    Tls.Spec.concatAll (x :: xs) = x ++ Tls.Spec.concatAll xs := by
  unfold Tls.Spec.concatAll
  rw [List.foldl_cons, foldl_app, ByteArray.empty_append]

/-- A successful bind's two halves. -/
theorem bind_ok_inv {α β : Type} {m : Except EncodeError α} {k : α → Except EncodeError β} {b : β}
    (h : (m >>= k) = .ok b) : ∃ a, m = .ok a ∧ k a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem pure_inv {α : Type} {a b : α} (h : (pure a : Except EncodeError α) = .ok b) : a = b := by
  cases h; rfl

/-- `encAll` is the specification's encoding of a list, element by element. -/
theorem encAll_mapM {T S : Type} {enc : T → Except EncodeError ByteArray}
    {spec : S → Except EncodeError ByteArray} {g : T → S}
    (hg : ∀ x b, spec (g x) = .ok b → enc x = .ok b) :
    ∀ (l : List T) (r : List ByteArray), (l.map g).mapM spec = .ok r →
      encAll enc l = .ok (Tls.Spec.concatAll r)
  | [], r, h => by
    have h : ([] : List ByteArray) = r := pure_inv h
    subst h; rfl
  | x :: xs, r, h => by
    rw [List.map_cons, List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    obtain ⟨bs', hbs, h⟩ := bind_ok_inv h
    have h := pure_inv h
    subst h
    rw [concatAll_cons]
    simp only [encAll, hg x b hb, encAll_mapM hg xs bs' hbs]

theorem vector_inv {floor ceiling n : Nat} {b e : ByteArray}
    (h : Tls.Spec.Encoder.vector floor ceiling b = .ok e) (hn : Tls.Spec.lengthWidth ceiling = n)
    (hc : ceiling < 256 ^ n) : framed n (.ok b) = .ok e := by
  unfold Tls.Spec.Encoder.vector at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hle
  have h := pure_inv h
  rw [framed_eq (by omega), ← h, hn]

theorem uint_inv {n v : Nat} {e : ByteArray} (h : Tls.Spec.Encoder.uint n v = .ok e) :
    Tls.Spec.uintBytes n v = e := by
  unfold Tls.Spec.Encoder.uint at h
  split at h
  · exact pure_inv h
  · cases h

/-- The specification's value of each field. -/
def shareOf (k : messages.KeyShareEntry) : Tls.Spec.KeyShareEntry :=
  { group := k.group.val, keyExchange := bs k.key_exchange.val }

def extensionsOf (f : messages.ClientHelloFields) : List Tls.Spec.ExtensionValue :=
  (match f.server_name with
    | none => []
    | some s => [.serverNameList [⟨0, bs s.val⟩]]) ++
  [.supportedVersionsClient [0x0304], .supportedGroups (f.groups.val.map (·.val)),
    .keyShareClient (f.key_shares.val.map shareOf),
    .signatureAlgorithms (f.signature_schemes.val.map (·.val))] ++
  (if f.alpn.val = [] then [] else [.alpn (f.alpn.val.map fun s => bs s.val)]) ++
  (match f.cookie with
    | none => []
    | some c => [.cookie (bs c.val)])

/-- Section 4.2.2's `ClientHello` with these fields. -/
def helloOf (f : messages.ClientHelloFields) : Tls.Spec.ClientHello :=
  { random := bs f.random.val
    legacySessionId := bs f.session_id.val
    cipherSuites := f.cipher_suites.val.map (·.val)
    legacyCompressionMethods := Tls.Spec.u8 0
    extensions := extensionsOf f }

theorem codes_inv {floor ceiling : Nat} {l : List Std.U16} {e : ByteArray}
    (h : Tls.Spec.Encoder.u16Vector floor ceiling (l.map (·.val)) = .ok e)
    (hn : Tls.Spec.lengthWidth ceiling = 2) (hc : ceiling < 256 ^ 2) :
    framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) l) = .ok e := by
  unfold Tls.Spec.Encoder.u16Vector at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  rw [encAll_mapM (fun x b hx => by rw [← uint_inv hx]; rfl) l r hr]
  exact vector_inv h hn hc

theorem extension_inv {v : Tls.Spec.ExtensionValue} {e : ByteArray}
    (h : Tls.Spec.encodeExtension v = .ok e) :
    ∃ d, Tls.Spec.encodeExtensionData v = .ok d ∧ extE v.type (.ok d) = .ok e := by
  unfold Tls.Spec.encodeExtension at h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  have h := pure_inv h
  refine ⟨d, hd, ?_⟩
  unfold extE
  rw [vector_inv hb (n := 2) (by decide) (by decide)]
  simp only [cat]
  rw [← h, ← uint_inv ht]; rfl

theorem shares_inv {k : messages.KeyShareEntry} {b : ByteArray}
    (h : Tls.Spec.encodeKeyShareEntry (shareOf k) = .ok b) : shareE k = .ok b := by
  unfold Tls.Spec.encodeKeyShareEntry at h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  have h := pure_inv h
  have hd := vector_inv hd (n := 2) (by decide) (by decide)
  unfold shareE
  rw [show framed 2 (.ok (bs k.key_exchange.val)) = .ok d from hd, ← h, ← uint_inv ht]; rfl

/-- Every list the client writes is the specification's. -/
theorem data_inv {T S : Type} {enc : T → Except EncodeError ByteArray}
    {spec : S → Except EncodeError ByteArray} {g : T → S}
    (hg : ∀ x b, spec (g x) = .ok b → enc x = .ok b) {l : List T} {floor ceiling : Nat}
    {d : ByteArray}
    (h : (do Tls.Spec.Encoder.vectorOf floor ceiling (← (l.map g).mapM spec)) = .ok d)
    (hn : Tls.Spec.lengthWidth ceiling = 2) (hc : ceiling < 256 ^ 2) :
    framed 2 (encAll enc l) = .ok d := by
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  rw [encAll_mapM hg l r hr]
  exact vector_inv h hn hc

theorem encAll_cons_inv {T : Type} {enc : T → Except EncodeError ByteArray} {x : T} {xs : List T}
    {e : ByteArray} (h : encAll enc (x :: xs) = .ok e) :
    ∃ a b, enc x = .ok a ∧ encAll enc xs = .ok b ∧ e = a ++ b := by
  obtain ⟨a, b, ha, hb, he⟩ := encAll_append enc (xs := [x]) (ys := xs) h
  simp only [encAll] at ha
  cases hx : enc x with
  | error d => rw [hx] at ha; cases ha
  | ok c =>
    rw [hx] at ha
    simp only [ByteArray.append_empty] at ha
    exact ⟨a, b, by rw [← ok_inj ha], hb, he⟩

theorem name_inv {s : Slice Std.U8} {a : ByteArray}
    (h : Tls.Spec.encodeExtension (.serverNameList [⟨0, bs s.val⟩]) = .ok a) :
    serverNameE (bs s.val) = .ok a := by
  obtain ⟨d, hd, h⟩ := extension_inv h
  rw [← h]
  unfold serverNameE
  simp only [Tls.Spec.encodeExtensionData] at hd
  have := data_inv (g := fun s : Slice Std.U8 => (⟨0, bs s.val⟩ : Tls.Spec.ServerName)) (l := [s])
    (enc := fun s : Slice Std.U8 => cat (.ok (Tls.Spec.u8 0)) (framed 2 (.ok (bs s.val))))
    (fun x b hx => by
      unfold Tls.Spec.encodeServerName at hx
      obtain ⟨t, ht, hx⟩ := bind_ok_inv hx
      obtain ⟨d, hd, hx⟩ := bind_ok_inv hx
      have hx := pure_inv hx
      rw [vector_inv hd (n := 2) (by decide) (by decide), ← hx, ← uint_inv ht]; rfl)
    (d := d) hd (by decide) (by decide)
  have hs : encAll (fun s : Slice Std.U8 => cat (.ok (Tls.Spec.u8 0)) (framed 2 (.ok (bs s.val)))) [s]
      = cat (.ok (Tls.Spec.u8 0)) (framed 2 (.ok (bs s.val))) := by
    simp only [encAll]
    cases cat (.ok (Tls.Spec.u8 0)) (framed 2 (.ok (bs s.val))) <;> simp
  rw [hs] at this
  rw [this]; rfl

theorem block_inv {f : messages.ClientHelloFields} {b : ByteArray}
    (h : encAll Tls.Spec.encodeExtension (extensionsOf f) = .ok b) : blockE f = .ok b := by
  unfold extensionsOf at h
  obtain ⟨x1, e10, h, hc, q1⟩ := encAll_append _ h
  obtain ⟨x2, e9, h, ha, q2⟩ := encAll_append _ h
  obtain ⟨e1, x3, hn, h, q3⟩ := encAll_append _ h
  obtain ⟨v, x4, hv, h, q4⟩ := encAll_cons_inv h
  obtain ⟨e6, x5, hg, h, q5⟩ := encAll_cons_inv h
  obtain ⟨e7, x6, hk, h, q6⟩ := encAll_cons_inv h
  obtain ⟨e8, x7, hs, q8, q7⟩ := encAll_cons_inv h
  have q8 := ok_inj q8
  subst q1 q2 q3 q4 q5 q6 q7 q8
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
  have p10 : cookiePartE f.cookie = .ok e10 := by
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
  have pv : v = Tls.Spec.u16 43 ++ Tls.Spec.u16 3 ++ Tls.Spec.u8 2 ++ Tls.Spec.u16 0x0304 := by
    have : Tls.Spec.encodeExtension (.supportedVersionsClient [0x0304]) = .ok
      (Tls.Spec.u16 43 ++ Tls.Spec.u16 3 ++ Tls.Spec.u8 2 ++ Tls.Spec.u16 0x0304) := by decide +kernel
    rw [this] at hv; exact (ok_inj hv).symm
  unfold blockE
  rw [p1, p6, p7, p8, p9, p10, pv]
  simp only [cat, ByteArray.append_assoc, ByteArray.append_empty]

/-- The octets `encode_client_hello` writes are the specification's, for every ClientHello it
encodes. -/
theorem hello_inv {f : messages.ClientHelloFields} {e : ByteArray}
    (h : Tls.Spec.encodeClientHello (helloOf f) = .ok e) : helloE f = .ok e := by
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
      (cat (framed 2 (encAll (fun v : Std.U16 => .ok (Tls.Spec.u16 v.val)) f.cipher_suites.val))
        (cat (framed 1 (.ok (Tls.Spec.u8 0))) (framed 2 (blockE f)))))) = .ok body := by
    unfold Tls.Spec.encodeClientHelloBody at hb
    simp only [show (helloOf f).random.size = 32 from by simp [helloOf], ne_eq, not_true_eq_false,
      ite_false] at hb
    obtain ⟨v, hv, hb⟩ := bind_ok_inv hb
    obtain ⟨s, hs, hb⟩ := bind_ok_inv hb
    obtain ⟨c, hc, hb⟩ := bind_ok_inv hb
    obtain ⟨m, hm, hb⟩ := bind_ok_inv hb
    obtain ⟨x, hx, hb⟩ := bind_ok_inv hb
    have hb := pure_inv hb
    unfold Tls.Spec.encodeExtensions at hx
    obtain ⟨r, hr, hx⟩ := bind_ok_inv hx
    have hr : encAll Tls.Spec.encodeExtension (extensionsOf f) = .ok (Tls.Spec.concatAll r) :=
      encAll_mapM (g := fun x => x) (fun _ _ h => h) _ r (by rw [List.map_id']; exact hr)
    rw [block_inv hr, show framed 2 (.ok (Tls.Spec.concatAll r)) = .ok x from
        vector_inv hx (n := 2) (by decide) (by decide),
      show framed 1 (.ok (bs f.session_id.val)) = .ok s from
        vector_inv hs (n := 1) (by decide) (by decide),
      show framed 1 (.ok (Tls.Spec.u8 0)) = .ok m from
        vector_inv hm (n := 1) (by decide) (by decide),
      codes_inv hc (by decide) (by decide)]
    simp only [cat]
    rw [← hb, ← uint_inv hv]
    simp only [ByteArray.append_assoc]
    rfl
  unfold helloE
  rw [hB, framed_eq hlt]
  simp only [cat]
  rw [← h, ← uint_inv ht, ← uint_inv hl, ByteArray.append_assoc]
  rfl

/-- `encode_client_hello`: writes section 4.2.2's ClientHello in its handshake message, octet for
octet, when the buffer holds it, and refuses when it does not. The position returned is where the
first `KeyShareEntry` starts. -/
theorem encode_client_hello_ok (w : codec.Writer) (f : messages.ClientHelloFields) (hw : WWf w)
    {e : ByteArray} (h : Tls.Spec.encodeClientHello (helloOf f) = .ok e) :
    messages.encode_client_hello w f ⦃ x => match x.1 with
      | .Ok a => St w e x.2.1 ∧ ∃ n, SharesAt f n ∧ a.val = w.len.val + n
      | .Err _ => room w < e.size ⦄ := by
  apply WP.spec_mono (encode_client_hello_spec w f hw)
  rintro ⟨r, w1, b⟩ ⟨hE, hat⟩
  rw [hello_inv h] at hE
  cases r with
  | Ok a =>
    obtain ⟨e', he, hs⟩ := hE
    exact ⟨by rw [ok_inj he]; exact hs, hat a rfl⟩
  | Err o => exact hE e rfl

end TlsClient.EncodeP
