/-
The response reader: `AwaitingHead::read` and `BodyReader::read`.

`awaiting_head_read_spec` is the theorem at `AwaitingHead::read`, for every input: the head
reader's result (`Spec.Head.parseHead`, by `parse_head_spec`) and, for a final head, the
framing's (`Spec.Framing.framing`, by `framing_spec`) over the head's minor version, status and
field lines, with the body reader the framing starts: done at once for no body or a zero
length. An interim response (RFC 9110 15.2, a 1xx status other than 101) returns its octets and
leaves the framing to the final head.

`body_read_spec` is the theorem at `BodyReader::read`: for a length (RFC 9112 6.3 item 6), the
first `min input left` octets are data and it is done exactly when they were all that was left;
for the chunked coding (RFC 9112 7.1), exactly the data and the octets `Spec.Chunked.feed` reads,
done exactly at the body's end and refused exactly where the automaton refuses; until the close
(RFC 9112 6.3 item 8), all of the input. A body that goes on takes all its input.
-/
import Http1.Proofs.Framing
import Http1.Proofs.Head
open Aeneas Aeneas.Std Result

namespace Http1.Head
namespace readLen

/-! ## What the head reader takes -/

theorem expect_len {w e bs x r} (h : expect w e bs = .ok (x, r)) : r.length < bs.length := by
  cases bs with
  | nil => simp [expect] at h
  | cons b t => simp only [expect] at h; split_ifs at h; cases h; simp

theorem eol_len {e bs x r} (h : eol e bs = .ok (x, r)) : r.length < bs.length := by
  cases bs with
  | nil => simp [eol] at h
  | cons b t =>
    simp only [eol] at h; split_ifs at h
    · have := expect_len h; simp; omega
    · cases h; simp

theorem skipEmpty_len : ∀ {bs r}, skipEmpty bs = .ok r → r.length ≤ bs.length
  | [], r, h => by simp [skipEmpty] at h
  | b :: t, r, h => by
    unfold skipEmpty at h
    split_ifs at h
    · cases t with
      | nil => cases h
      | cons c t' =>
        simp only at h
        split_ifs at h
        have := skipEmpty_len h; simp; omega
    · have := skipEmpty_len h; simp; omega
    · cases h; simp

theorem version_len {bs m r} (h : version bs = .ok (m, r)) : m ≤ 1 ∧ r.length + 8 ≤ bs.length := by
  unfold version at h
  split_ifs at h <;> cases h <;> simp <;> omega

theorem digit_len {bs x r} (h : digit bs = .ok (x, r)) : r.length < bs.length := by
  cases bs with
  | nil => simp [digit] at h
  | cons b t => simp only [digit] at h; split_ifs at h; cases h; simp

theorem statusCode_len {bs x r} (h : statusCode bs = .ok (x, r)) : r.length ≤ bs.length := by
  unfold statusCode at h
  split at h; · cases h
  rename_i a1 r1 h1
  split at h; · cases h
  rename_i a2 r2 h2
  split at h; · cases h
  rename_i a3 r3 h3
  cases h
  have := digit_len h1; have := digit_len h2; have := digit_len h3; omega

theorem reason_len {bs x r} (h : reason bs = .ok (x, r)) : r.length ≤ bs.length := by
  induction bs with
  | nil => simp [reason] at h
  | cons b t ih =>
    simp only [reason] at h; split_ifs at h
    · have := expect_len h; simp; omega
    · cases h; simp
    · have := ih h; simp; omega

theorem statusEnd_len {bs x r} (h : statusEnd bs = .ok (x, r)) : r.length ≤ bs.length := by
  cases bs with
  | nil => simp [statusEnd] at h
  | cons b t =>
    simp only [statusEnd] at h; split_ifs at h
    · have := reason_len h; simp; omega
    · have := expect_len h; simp; omega
    · cases h; simp

theorem statusLine_len {bs m c r} (h : statusLine bs = .ok ((m, c), r)) :
    m ≤ 1 ∧ r.length + 8 ≤ bs.length := by
  unfold statusLine at h
  split at h; · cases h
  rename_i r0 h0
  split at h; · cases h
  rename_i m1 r1 h1
  split at h; · cases h
  rename_i r2 h2
  split at h; · cases h
  rename_i c3 r3 h3
  split at h; · cases h
  rename_i r4 h4
  cases h
  have := skipEmpty_len h0; have := version_len h1; have := expect_len h2
  have := statusCode_len h3; have := statusEnd_len h4; omega

theorem dw_len (p : Nat → Bool) (l : List Nat) : (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.dropWhile_cons]; split <;> simp <;> omega

theorem fieldLine_len {bs x r} (h : fieldLine bs = .ok (x, r)) : r.length ≤ bs.length := by
  unfold fieldLine at h
  split at h; · cases h
  rename_i b r1 heq1
  have l1 := congrArg List.length heq1
  have := dw_len isTchar bs
  split_ifs at h
  split at h; · cases h
  rename_i c s heq2
  have l2 := congrArg List.length heq2
  have := dw_len isWs r1
  simp only [List.length_cons] at l1 l2
  split_ifs at h
  · split at h
    · rename_i heq3; cases h
      have := eol_len heq3; have := dw_len isValueByte (c :: s); simp at this ⊢; omega
    · cases h
  · split at h
    · rename_i heq3; cases h
      have := eol_len heq3; simp at this ⊢; omega
    · cases h

theorem fieldLinesFuel_len {n acc bs x r} (h : fieldLinesFuel n acc bs = .ok (x, r)) :
    r.length ≤ bs.length := by
  induction n generalizing acc bs with
  | zero => simp [fieldLinesFuel] at h
  | succ n ih =>
    cases bs with
    | nil => simp [fieldLinesFuel] at h
    | cons b t =>
      simp only [fieldLinesFuel] at h
      split_ifs at h
      · split at h
        · rename_i heq; cases h; have := expect_len heq; simp; omega
        · cases h
      · cases h; simp
      · split at h <;> cases h
      · split at h
        · rename_i f t' heq
          have := ih h; have := fieldLine_len heq; omega
        · cases h

/-- A head the reader finds: minor version 0 or 1, and at least the eight octets of
`HTTP/1.x`, within its input. -/
theorem readHead_ok {bs P} (h : readHead bs = .ok P) :
    P.minor ≤ 1 ∧ 8 ≤ P.used ∧ P.used ≤ bs.length := by
  unfold readHead at h
  split at h; · cases h
  rename_i m c r h1
  split at h; · cases h
  rename_i fs t h2
  split_ifs at h
  cases h
  have := statusLine_len h1
  have := fieldLinesFuel_len h2
  simp only
  omega

theorem parseHead_some {bs P} (h : parseHead bs = .ok (some P)) :
    P.minor ≤ 1 ∧ 0 < P.used ∧ P.used ≤ bs.length := by
  unfold parseHead at h
  split at h
  · cases h
    rename_i heq
    have := readHead_ok heq
    simp only [List.length_take] at this
    omega
  · split_ifs at h <;> cases h
  · cases h

end readLen
end Http1.Head

namespace http1
open Http1.Chunked frame
namespace reader

/-! ## The chunked automaton -/

theorem step_out {s t : St} {b : Nat} {o : List Nat} (h : step s b = some (t, o)) :
    o.length ≤ 1 := by
  unfold step at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; cases h; simp
  · cases h; simp
  · split_ifs at h <;> cases h; simp
  · split_ifs at h <;> cases h; simp
  · split_ifs at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; cases h; simp
  · cases h

/-- What `feed` takes and gives: at most its input, at most one data octet for each octet taken,
and all its input unless the body ended. -/
theorem feed_bounds (s : St) (l : List Nat) {t : St} {o : List Nat} {n : Nat}
    (h : feed s l = some (t, o, n)) :
    n ≤ l.length ∧ o.length ≤ n ∧ (t.phase ≠ .done → n = l.length) := by
  induction l generalizing s t o n with
  | nil => simp [feed] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | cons b l ih =>
    by_cases hd : s.phase = .done
    · rw [feed_done _ _ hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [hd]
    · rw [feed_cons _ _ _ hd] at h
      cases hs : step s b with
      | none => rw [hs] at h; cases h
      | some p =>
        obtain ⟨s', o1⟩ := p
        rw [hs] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨t', o', n'⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl, rfl⟩ := h2
        obtain ⟨i1, i2, i3⟩ := ih s' h1
        have := step_out hs
        simp only [List.length_cons, List.length_append]
        refine ⟨by omega, by omega, fun ht => ?_⟩
        have := i3 ht; omega

theorem usize_le_u64 : Usize.max ≤ U64.max := by
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits, U64.max, U64.numBits]

/-- `usize::try_from(x)` for an `x` that fits. -/
theorem usize_try_spec (x : Std.U64) (h : x.val ≤ Usize.max) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x
      ⦃ r => ∃ y : Std.Usize, r = .Ok y ∧ y.val = x.val ⦄ := by
  unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  rw [if_pos (by rw [UScalar.max_USize_eq]; exact h)]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  simp only [Usize.max, Usize.numBits] at h
  omega

/-- What `BodyReader::read` does for a body of `left` octets still to come. -/
def LengthRead (self : response.BodyReader) (left : Std.U64) (input : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8)
    (r : core.result.Result (response.Body × Std.Usize) response.BodyError ×
      alloc.vec.Vec Std.U8) : Prop :=
  let take := min input.length left.val
  r.2.val = out.val ++ input.val.take take ∧ ∃ body n, r.1 = .Ok (body, n) ∧ n.val = take ∧
    if take = left.val then body = .Done ⟨self.keep_alive⟩
    else take = input.length ∧ ∃ l : Std.U64, l.val = left.val - take ∧
      body = .More { self with rest := .Length l }

theorem length_read_spec (self : response.BodyReader) (left : Std.U64) (input : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (hr : self.rest = .Length left)
    (hc : out.length + input.length ≤ Usize.max) :
    self.read input out ⦃ r => LengthRead self left input out r ⦄ := by
  unfold response.BodyReader.read
  rw [hr]
  simp only
  have hil := Slice.length_ineq input
  apply WP.spec_bind (u64_of_spec (Slice.len input) (by
    rw [Slice.len_val]; exact le_trans hil usize_le_u64))
  rintro r ⟨y, rfl, hy⟩
  simp only [core.result.Result.unwrap_or, lift, bind_ok]
  rw [Slice.len_val] at hy
  have hmin : (core.cmp.impls.OrdU64.min y left).val = min input.length left.val := by
    simp [hy, Slice.length]
  have hmle : (core.cmp.impls.OrdU64.min y left).val ≤ Usize.max := by
    rw [hmin]; simp only [Slice.length] at hil ⊢; omega
  apply WP.spec_bind (usize_try_spec _ hmle)
  rintro r1 ⟨take, rfl, htake⟩
  simp only [core.result.Result.unwrap_or, bind_ok]
  rw [hmin] at htake
  have htl : take.val ≤ input.length := by rw [htake]; omega
  apply WP.spec_bind (get_to_spec input take htl)
  rintro o ⟨t, rfl, ht⟩
  rw [frame.unwrap_some]
  simp only [bind_ok]
  have htlen : t.length = take.val := by
    simp only [Slice.length, ht, List.length_take]; simp only [Slice.length] at htl; omega
  apply WP.spec_bind (extend_spec out t (by rw [htlen]; omega))
  intro out1 hout1
  step as ⟨l1, hl1⟩
  rw [hmin] at hl1
  have h1 : take ≤ Slice.len input := by
    have := Slice.len_val input; scalar_tac
  have hlo : (alloc.vec.Vec.len out1).val = out.length + take.val := by
    simp only [Slice.length] at htlen
    simp [alloc.vec.Vec.len, hout1, htlen, alloc.vec.Vec.length]
  simp only [massert, h1, ite_true, bind_ok]
  step as ⟨i4, hi4⟩
  have h2 : i4 ≤ take := by
    have : (alloc.vec.Vec.len out).val = out.length := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
    scalar_tac
  have hlv : (Slice.len input).val = input.length := Slice.len_val input
  have hsame : out.val ++ t.val = out.val ++ input.val.take (min input.length left.val) := by
    rw [ht, htake]
  by_cases h3 : take.val = left.val
  · have hz : l1 = 0#u64 := by
      apply UScalar.eq_of_val_eq; rw [hl1, ← htake, h3, Nat.sub_self]; rfl
    simp only [h2, hz, ite_true, bind_ok, decide_true, Bool.true_or, WP.spec_ok]
    refine ⟨by rw [hout1, hsame], _, _, rfl, htake, ?_⟩
    rw [if_pos (by omega)]
  · have hz : ¬ l1 = 0#u64 := by
      intro e; have := congrArg UScalar.val e; rw [hl1, ← htake] at this
      have : (0#u64 : Std.U64).val = 0 := rfl
      omega
    have h4 : take = Slice.len input := by
      apply UScalar.eq_of_val_eq; rw [hlv]; omega
    have h5 : i4 ≤ Slice.len input := by rw [← h4]; exact h2
    simp only [h2, hz, h4, h5, ite_true, ite_false, bind_ok, decide_true, Bool.or_true,
      WP.spec_ok, decide_false]
    refine ⟨by rw [hout1, hsame], _, _, rfl, by rw [← h4]; exact htake, ?_⟩
    rw [if_neg (by omega)]
    refine ⟨by omega, l1, by rw [hl1], rfl⟩

/-- What `BodyReader::read` does for a chunked body: what the automaton reads from the decoder's
state. -/
def ChunkedRead (self : response.BodyReader) (d : chunked.ChunkedDecoder) (input : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8)
    (r : core.result.Result (response.Body × Std.Usize) response.BodyError ×
      alloc.vec.Vec Std.U8) : Prop :=
  match feed (abs d) (vals input.val) with
  | none => ∃ e, r.1 = .Err (.Chunked e)
  | some (t, o, n) => ∃ body m, r.1 = .Ok (body, m) ∧ m.val = n ∧ vals r.2.val = vals out.val ++ o ∧
      if t.phase = .done then body = .Done ⟨self.keep_alive⟩
      else n = input.length ∧ ∃ d', abs d' = t ∧ Inv d' ∧
        body = .More { self with rest := .Chunked d' }

theorem chunked_read_spec (self : response.BodyReader) (d : chunked.ChunkedDecoder)
    (input : Slice Std.U8) (out : alloc.vec.Vec Std.U8) (hr : self.rest = .Chunked d)
    (hi : Inv d) (hc : out.length + input.length ≤ Usize.max) :
    self.read input out ⦃ r => ChunkedRead self d input out r ⦄ := by
  unfold response.BodyReader.read ChunkedRead
  rw [hr]
  simp only
  step with decode_spec d input out hi hc as ⟨r, d1, out1, h⟩
  rcases r with n | e
  · obtain ⟨hi1, o, ho, hf⟩ := h
    rw [hf]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hb := feed_bounds _ _ hf
    rw [vals_length, vals_length] at hb
    obtain ⟨b1, b2, b3⟩ := hb
    apply WP.spec_bind (is_done_spec d1)
    intro dn hdn
    have hph : (abs d1).phase = .done ↔ dn = true := by
      rw [hdn]; simp only [abs]; cases d1.state <;> simp [absPhase]
    have hlv : (Slice.len input).val = input.length := Slice.len_val input
    have h1 : n ≤ Slice.len input := by scalar_tac
    have hol : (alloc.vec.Vec.len out1).val = out.length + o.length := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length, ho]
    simp only [massert, h1, ite_true, bind_ok]
    step as ⟨i2, hi2⟩
    have h2 : i2 ≤ n := by
      have : (alloc.vec.Vec.len out).val = out.length := by
        simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
      scalar_tac
    have hvo : vals out1.val = vals out.val ++ vals o := by rw [ho]; simp [vals]
    by_cases hd : dn = true
    · simp only [h2, hd, ite_true, bind_ok, Bool.true_or, WP.spec_ok]
      refine ⟨response.Body.Done ⟨self.keep_alive⟩, n, rfl, rfl, hvo, ?_⟩
      rw [if_pos (hph.mpr hd)]
    · have hn : n = Slice.len input := by
        apply UScalar.eq_of_val_eq; rw [hlv]; exact b3 (fun e => hd (hph.mp e))
      have hdf : dn = false := by simpa using hd
      have h2' : i2 ≤ Slice.len input := by rw [← hn]; exact h2
      have h1' : Slice.len input ≤ Slice.len input := le_refl _
      subst hn
      simp only [h2', h1', hdf, ite_true, Bool.false_or, decide_true, bind_ok, WP.spec_ok,
        Bool.false_eq_true, ite_false]
      refine ⟨response.Body.More { self with rest := .Chunked d1 }, Slice.len input, rfl, rfl, hvo, ?_⟩
      rw [if_neg (fun e => hd (hph.mp e))]
      exact ⟨b3 (fun e => hd (hph.mp e)), d1, rfl, hi1, rfl⟩
  · rw [h]
    simp only [core.result.Result.map_err, bind_ok,
      P.Insts.CoreOpsFunctionFnOnceTupleChunkedErrorBodyError,
      P.Insts.CoreOpsFunctionFnOnceTupleChunkedErrorBodyError.call_once,
      response.BodyError.Chunked.constructor, core.result.Result.Insts.CoreOpsTry.branch,
      residual_eq, WP.spec_ok]
    simp only [bind_ok, bind_tc_ok, bind_assoc_eq, core.result.Result.Insts.CoreOpsTry.branch,
      residual_eq, WP.spec_ok]
    exact ⟨e, trivial⟩

/-- `BodyReader::read` for a body that runs until the close: all its input is data. -/
theorem until_close_read_spec (self : response.BodyReader) (input : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (hr : self.rest = .UntilClose)
    (hc : out.length + input.length ≤ Usize.max) :
    self.read input out ⦃ r => r.2.val = out.val ++ input.val ∧ ∃ n, r.1 = .Ok (.More self, n) ∧
      n.val = input.length ⦄ := by
  unfold response.BodyReader.read
  rw [hr]
  simp only
  apply WP.spec_bind (extend_spec out input hc)
  intro out1 ho
  have hlv : (Slice.len input).val = input.length := Slice.len_val input
  simp only [massert, le_refl, ite_true, bind_ok]
  step as ⟨i2, hi2⟩
  have h2 : i2 ≤ Slice.len input := by
    have : (alloc.vec.Vec.len out).val = out.length := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
    have : (alloc.vec.Vec.len out1).val = out.length + input.length := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length, ho, Slice.length]
    scalar_tac
  simp only [h2, ite_true, bind_ok, decide_true, WP.spec_ok]
  exact ⟨ho, _, rfl, hlv⟩

/-- **`BodyReader::read` reads the body as its framing says.** With room in `out` for the input:
for a body of `left` octets, it appends the first `min input left` octets of the input and is
done exactly when they were all that was left; for a chunked body, it appends exactly the data
the automaton reads, takes the octets it reads, is done exactly when the automaton reaches the
body's end, and refuses exactly an input the automaton can't take; for a body that runs until
the close, it appends all its input and goes on. A body that goes on takes all its input. -/
theorem body_read_spec (self : response.BodyReader) (input : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (hc : out.length + input.length ≤ Usize.max)
    (hi : ∀ d, self.rest = .Chunked d → Inv d) :
    self.read input out ⦃ r => match self.rest with
      | .Length left => LengthRead self left input out r
      | .Chunked d => ChunkedRead self d input out r
      | .UntilClose => r.2.val = out.val ++ input.val ∧ ∃ n, r.1 = .Ok (.More self, n) ∧
          n.val = input.length ⦄ := by
  cases h : self.rest with
  | Length left => exact length_read_spec self left input out h hc
  | Chunked d => exact chunked_read_spec self d input out h (hi d h) hc
  | UntilClose => exact until_close_read_spec self input out h hc

/-! ## `AwaitingHead::read` -/

/-- An interim response (RFC 9110 15.2): 1xx but 101, which ends the HTTP/1.1 exchange. -/
def isInterim (status : Nat) : Bool := 100 ≤ status && status ≤ 199 && status ≠ 101

/-- What `parse_head` gives, as `AwaitingHead::read` needs it: a head takes some of its input,
and its minor version is 0 or 1. -/
def HeadOk (input : Slice Std.U8)
    (r : core.result.Result (Option (head.ResponseHead × Std.Usize)) head.HeadError) : Prop :=
  ∀ parsed used, r = .Ok (some (parsed, used)) →
    0 < used.val ∧ used.val ≤ input.length ∧ parsed.minor_version.val ≤ 1

/-- The body reader a framing starts: done at once for no body or a length of zero. -/
def BodyStart (b : Http1.Framing.Body) (k : Bool) (body : response.Body) : Prop :=
  match b with
  | .empty => body = .Done ⟨k⟩
  | .length n => if n = 0 then body = .Done ⟨k⟩
      else ∃ l : Std.U64, l.val = n ∧ body = .More ⟨.Length l, k⟩
  | .chunked => ∃ d, abs d = init ∧ Inv d ∧ body = .More ⟨.Chunked d, k⟩
  | .untilClose => body = .More ⟨.UntilClose, k⟩

/-- What `AwaitingHead::read` returns for what `parse_head` returned. -/
def HeadReadRel (self : response.AwaitingHead)
    (r : core.result.Result (Option (head.ResponseHead × Std.Usize)) head.HeadError)
    (res : core.result.Result response.HeadRead head.HeadError) : Prop :=
  match r with
  | .Err e => res = .Err e
  | .Ok none => res = .Ok (.More self)
  | .Ok (some (parsed, used)) =>
    if isInterim parsed.status.val then res = .Ok (.Interim self used)
    else match Http1.Framing.framing parsed.status.val parsed.minor_version.val parsed.fieldNats
        self.request_is_head with
      | .error f => res = .Err (refusalErr f)
      | .ok (b, k) => ∃ body, res = .Ok (.Final parsed body used) ∧ BodyStart b k body

theorem is_interim_spec (h : head.ResponseHead) :
    h.is_interim ⦃ b => b = isInterim h.status.val ⦄ := by
  unfold head.ResponseHead.is_interim isInterim
  split_ifs with h1 h2
  · simp only [WP.spec_ok]
    have : (h.status != 101#u16) = decide (h.status.val ≠ 101) := by
      by_cases e : h.status = 101#u16
      · have : h.status.val = 101 := by rw [e]; rfl
        simp [e, this]
      · have : h.status.val ≠ 101 := fun x => e (UScalar.eq_of_val_eq (by rw [x]; rfl))
        simp [e, this]
    rw [this]
    have a1 : 100 ≤ h.status.val := by scalar_tac
    have a2 : h.status.val ≤ 199 := by scalar_tac
    simp [a1, a2]
  · have : ¬ h.status.val ≤ 199 := by scalar_tac
    simp [WP.spec_ok, this]
  · have : ¬ 100 ≤ h.status.val := by scalar_tac
    simp [WP.spec_ok, this]

/-- `AwaitingHead::read` over what `parse_head` gives: for any `Q` that `parse_head` keeps with
`HeadOk`, the result is `HeadReadRel` of a result with `Q`. -/
theorem awaiting_read_spec (self : response.AwaitingHead) (input : Slice Std.U8)
    (Q : core.result.Result (Option (head.ResponseHead × Std.Usize)) head.HeadError → Prop)
    (hp : head.parse_head input ⦃ r => HeadOk input r ∧ Q r ⦄) :
    self.read input ⦃ res => ∃ r, Q r ∧ HeadReadRel self r res ⦄ := by
  unfold response.AwaitingHead.read
  apply WP.spec_bind hp
  rintro r ⟨hr, hq⟩
  refine WP.spec_mono (P₀ := fun res => HeadReadRel self r res) ?_ (fun res h => ⟨r, hq, h⟩)
  rcases r with (_ | ⟨parsed, used⟩) | e
  · simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, HeadReadRel]
  · obtain ⟨h1, h2, h3⟩ := hr parsed used rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hlv : (Slice.len input).val = input.length := Slice.len_val input
    have g1 : used > 0#usize := by scalar_tac
    have g2 : used ≤ Slice.len input := by scalar_tac
    step
    step
    step with is_interim_spec as ⟨b, hb⟩
    simp only [HeadReadRel]
    subst hb
    by_cases hi : isInterim parsed.status.val = true
    · simp only [hi, ite_true, WP.spec_ok]
    · have hf : isInterim parsed.status.val = false := by simpa using hi
      simp only [hf, Bool.false_eq_true, ite_false]
      apply WP.spec_bind (framing_spec parsed self.request_is_head h3)
      intro r1 hr1
      cases hs : Http1.Framing.framing parsed.status.val parsed.minor_version.val
          parsed.fieldNats self.request_is_head with
      | error f =>
        rw [hs] at hr1
        rcases r1 with ⟨bf, k⟩ | e
        · simp [ofRes, Except.mapError] at hr1
        · simp only [ofRes, Except.mapError, Except.error.injEq] at hr1
          subst hr1
          simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, residual_eq]
      | ok p =>
        obtain ⟨b', k'⟩ := p
        rw [hs] at hr1
        rcases r1 with ⟨bf, k⟩ | e
        · simp only [ofRes, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at hr1
          obtain ⟨rfl, rfl⟩ := hr1
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
          cases bf with
          | Empty => simp [WP.spec_ok, absBody, BodyStart]
          | UntilClose => simp [WP.spec_ok, absBody, BodyStart]
          | Chunked =>
            simp only [absBody, BodyStart]
            apply WP.spec_bind new_spec
            rintro d ⟨hd1, hd2⟩
            simp only [WP.spec_ok]
            exact ⟨_, rfl, d, hd1, hd2, rfl⟩
          | Length l =>
            simp only [absBody, BodyStart]
            split
            · simp only [WP.spec_ok]
              exact ⟨_, rfl, by rw [if_pos (by rfl)]⟩
            · rename_i hn
              have : l.val ≠ 0 := fun e => hn (UScalar.eq_of_val_eq (by rw [e]; rfl))
              simp only [WP.spec_ok, this, ite_false]
              exact ⟨_, rfl, l, rfl, rfl⟩
        · simp [ofRes, Except.mapError] at hr1
  · simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, HeadReadRel, residual_eq]


/-! ## `AwaitingHead::read` over the head reader -/

/-- What `AwaitingHead::read` returns for the specification reader's result `R` on its input: the
reader's refusal; `More` while the reader needs more; `Interim` with the head's octets for an
interim response; and otherwise the framing's refusal, or the head the reader found with the body
reader its framing (RFC 9112 6.3) starts. -/
def HeadReadSpec (self : response.AwaitingHead)
    (R : Except Http1.Head.Error (Option Http1.Head.Parsed))
    (res : core.result.Result response.HeadRead head.HeadError) : Prop :=
  match R with
  | .error e => res = .Err (HeadProof.errOf e)
  | .ok none => res = .Ok (.More self)
  | .ok (some P) =>
    if isInterim P.status then ∃ used : Std.Usize, used.val = P.used ∧ res = .Ok (.Interim self used)
    else match Http1.Framing.framing P.status P.minor P.fields self.request_is_head with
      | .error f => res = .Err (refusalErr f)
      | .ok (b, k) => ∃ parsed body used, res = .Ok (.Final parsed body used) ∧
          parsed.minor_version.val = P.minor ∧ parsed.status.val = P.status ∧
          parsed.fieldNats = P.fields ∧ used.val = P.used ∧ BodyStart b k body

/-- **`AwaitingHead::read`, for every input.** The head reader's result on the input's octets
(`Spec.Head.parseHead`), then for a final head the framing's (`Spec.Framing.framing`) over the
head's minor version, status and field lines, and the body reader that framing starts. -/
theorem awaiting_head_read_spec (self : response.AwaitingHead) (input : Slice Std.U8) :
    self.read input ⦃ res => HeadReadSpec self (Http1.Head.parseHead (vals input.val)) res ⦄ := by
  have hp := WP.spec_mono (HeadProof.parse_head_spec input) (P₁ := fun r =>
      HeadOk input r ∧ HeadProof.HeadOut r (Http1.Head.parseHead (vals input.val))) (by
    intro r hs
    refine ⟨?_, hs⟩
    intro parsed used hr
    subst hr
    cases hR : Http1.Head.parseHead (vals input.val) with
    | error e => rw [hR] at hs; simp [HeadProof.HeadOut] at hs
    | ok o =>
      cases o with
      | none => rw [hR] at hs; simp [HeadProof.HeadOut] at hs
      | some P =>
        rw [hR] at hs
        simp only [HeadProof.HeadOut] at hs
        obtain ⟨h1, -, -, h4⟩ := hs
        have := Http1.Head.readLen.parseHead_some hR
        simp only [vals, List.length_map] at this
        refine ⟨by omega, by simp only [Slice.length]; omega, by omega⟩)
  apply WP.spec_mono (awaiting_read_spec self input _ hp)
  rintro res ⟨r, hs, hres⟩
  simp only [HeadReadSpec]
  cases hR : Http1.Head.parseHead (vals input.val) with
  | error e =>
    rw [hR] at hs
    rcases r with (_ | ⟨_, _⟩) | e' <;> simp [HeadProof.HeadOut] at hs
    subst hs
    simpa [HeadReadRel] using hres
  | ok o =>
    cases o with
    | none =>
      rw [hR] at hs
      rcases r with (_ | ⟨_, _⟩) | e' <;> simp [HeadProof.HeadOut] at hs
      simpa [HeadReadRel] using hres
    | some P =>
      rw [hR] at hs
      rcases r with (_ | ⟨parsed, used⟩) | e' <;> simp only [HeadProof.HeadOut] at hs
      obtain ⟨h1, h2, h3, h4⟩ := hs
      have hfn : parsed.fieldNats = P.fields := h3
      simp only [HeadReadRel, h1, h2, hfn] at hres
      simp only
      split_ifs at hres ⊢
      · exact ⟨used, h4, hres⟩
      · split at hres
        · exact hres
        · obtain ⟨body, hb, hbs⟩ := hres
          exact ⟨parsed, body, used, hb, h1, h2, hfn, h4, hbs⟩

end reader
end http1
