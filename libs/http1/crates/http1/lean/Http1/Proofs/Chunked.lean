/-
The chunked decoder on the extracted code. `decode_spec`: from every state the decoder reaches,
`decode` is the automaton of `Http1.Spec.Chunked` (RFC 9112 7.1) over the input's octets. It
fails exactly where the automaton has no step, and otherwise takes the octets the automaton
reads, appends the data octets it gives and stops in the automaton's state. The one hypothesis is
room in `out` for the input (`usize::MAX` octets in all), which `Vec` keeps in Rust. `new_spec`:
a new decoder is the automaton's start. Hex digits are ct-hex's `nibble`, bound to its extraction
and proved there (`ct_hex.nibble_spec`).
-/
import Http1.Funs
import Http1.Spec.Chunked
import CtHex.Proofs.Entry
open Aeneas Aeneas.Std Result

namespace http1

open Http1.Chunked

attribute [local step] ct_hex.nibble_spec

@[step] theorem first_spec {T : Type} (s : Slice T) :
    core.slice.Slice.first s ⦃ o => o = s.val.head? ⦄ := by
  simp [core.slice.Slice.first, WP.spec_ok]

@[step] theorem is_separator_spec (b : Std.U8) :
    chunked.is_separator b ⦃ r => r = decide (b.val = 59 ∨ b.val = 32 ∨ b.val = 9) ⦄ := by
  unfold chunked.is_separator
  split_ifs <;> simp_all [WP.spec_ok]
  all_goals scalar_tac

/-- `?` on an error of the same type passes the error on. -/
theorem residual_eq {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- `out.extend_from_slice(s)` appends `s`, given room for it. -/
@[step] theorem extend_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ w => w.val = v.val ++ s.val ⦄ := by
  simp only [alloc.vec.Vec.extend_from_slice, h, _root_.dite_true]
  apply WP.spec_bind (List.clone_spec (fun x _ => by
    simp [liftFun1, core.clone.impls.CloneU8.clone]))
  rintro l ⟨hl, -⟩
  simp [WP.spec_ok, hl]

/-- `s.get(..e)` is the first `e` elements, given `e` at most the length. -/
@[step] theorem get_to_spec (s : Slice Std.U8) (e : Std.Usize) (h : e.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := e }
      ⦃ o => ∃ t : Slice Std.U8, o = some t ∧ t.val = s.val.take e.val ⦄ := by
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, h]

/-- `s.get(i..)` is all but the first `i` elements, given `i` at most the length. -/
@[step] theorem get_from_spec (s : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := i }
      ⦃ o => ∃ t : Slice Std.U8, o = some t ∧ t.val = s.val.drop i.val ⦄ := by
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, h]

/-- `usize::try_from(x).unwrap_or(usize::MAX)`: `x`, or `usize::MAX` past it. -/
@[step] theorem usize_of_spec (x : Std.U64) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x
      ⦃ r => (core.result.Result.unwrap_or r core.num.Usize.MAX).val = min x.val Usize.max ⦄ := by
  unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  split <;> rename_i h <;> rw [UScalar.max_USize_eq] at h <;>
    simp only [WP.spec_ok, core.result.Result.unwrap_or]
  · have hm : x.val % 2 ^ UScalarTy.Usize.numBits = x.val := by
      apply Nat.mod_eq_of_lt
      simp only [Usize.max, Usize.numBits] at h
      have := Nat.two_pow_pos UScalarTy.Usize.numBits
      omega
    rw [UScalar.cast_val_eq, hm]; omega
  · simp [core.num.Usize.MAX]; omega

/-- `u64::try_from(n)` for an `n` that fits. -/
@[step] theorem u64_of_spec (x : Std.Usize) (h : x.val ≤ U64.max) :
    U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x
      ⦃ r => ∃ y : Std.U64, r = .Ok y ∧ y.val = x.val ⦄ := by
  unfold U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
  simp [h, WP.spec_ok]

theorem hex_lt {b x : Nat} (h : hex b = some x) : x < 16 := by
  unfold hex ct_hex.hexValue at h
  split_ifs at h <;> simp at h <;> omega

theorem shift_or (v x : Nat) (hx : x < 16) : (v <<< 4) ||| x = 16 * v + x := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hx), Nat.shiftLeft_eq]; ring

@[step] theorem line_max_spec : chunked.CHUNK_LINE_BYTES_MAX ⦃ x => x.val = lineMax ⦄ := by
  unfold chunked.CHUNK_LINE_BYTES_MAX lineMax; step*

@[step] theorem trailer_max_spec : chunked.TRAILER_BYTES_MAX ⦃ x => x.val = trailerMax ⦄ := by
  unfold chunked.TRAILER_BYTES_MAX trailerMax; step*

theorem size_start_eq : chunked.SIZE_START = chunked.State.Size 0#u64 0#u8 false := by
  unfold chunked.SIZE_START; rfl

/-- The automaton's phase of a decoder state. -/
def absPhase : chunked.State → Phase
  | .Size v d t => .size v.val d.val t
  | .Data l => .data l.val
  | .DataEnd c => .dataEnd c
  | .Trailer b => .trailer b
  | .Done => .done

/-- The automaton's state of a decoder. -/
def abs (d : chunked.ChunkedDecoder) : St := ⟨absPhase d.state, d.line_bytes.val, d.trailer_bytes.val⟩

/-- What every reachable decoder state keeps: the counters within their caps, a size within its
digits, and chunk data with an octet left. -/
def PhaseOk : chunked.State → Prop
  | .Size v d _ => d.val ≤ digitsMax ∧ v.val < 16 ^ d.val
  | .Data l => 0 < l.val
  | _ => True

def Inv (d : chunked.ChunkedDecoder) : Prop :=
  d.line_bytes.val ≤ lineMax ∧ d.trailer_bytes.val ≤ trailerMax ∧ PhaseOk d.state

theorem size_byte_spec (self : chunked.ChunkedDecoder) (byte : Std.U8) (size : Std.U64)
    (digits : Std.U8) (tail : Bool) (hl : self.line_bytes.val ≤ lineMax)
    (hd : digits.val ≤ digitsMax) (hv : size.val < 16 ^ digits.val) :
    self.size_byte byte size digits tail ⦃ r =>
      match r.1 with
      | .Ok st => sizeByte size.val digits.val tail self.line_bytes.val byte.val =
          some (absPhase st, r.2.line_bytes.val) ∧ r.2.trailer_bytes = self.trailer_bytes ∧
          r.2.line_bytes.val ≤ lineMax ∧ PhaseOk st
      | .Err _ => sizeByte size.val digits.val tail self.line_bytes.val byte.val = none ⦄ := by
  unfold chunked.ChunkedDecoder.size_byte chunked.CHUNK_SIZE_DIGITS_MAX
  step*
  all_goals (simp only [sizeByte, absPhase, PhaseOk, lineMax, digitsMax, hex] at *)
  all_goals (try simp_all) <;> (try scalar_tac)
  all_goals (rcases o with _ | v <;> simp only [Option.map_none, Option.map_some] at o_post <;>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok, ← o_post])
  all_goals (try step*)
  all_goals first
    -- A separator is no hex digit.
    | (exfalso; rcases b_post with h | h | h <;> simp [ct_hex.hexValue, h] at o_post; done)
    | (exact ())
    | rfl
    | (simp [r1_post]; done)
    | skip
  -- A hex digit: the new size is the old times 16 plus the digit, below 16 to the digits.
  all_goals
    have hx : v.val < 16 := hex_lt o_post.symm
    have hp : 16 ^ digits.val ≤ 16 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : size.val <<< 4 < U64.size := by
      have hs : U64.size = 18446744073709551616 := by simp [U64.size, U64.numBits]
      rw [Nat.shiftLeft_eq, hs]; omega
    have h4 : i4.val = 16 * size.val + v.val := by
      rw [i4_post, UScalar.val_or, i2_post, i3_post, Nat.mod_eq_of_lt hlt, shift_or _ _ hx]
    refine ⟨by simp [h4, i5_post, i_post], by omega, by omega, ?_⟩
    rw [h4, i5_post, pow_succ]; omega


theorem trailer_byte_spec (self : chunked.ChunkedDecoder) (byte : Std.U8) (blank : Bool)
    (ht : self.trailer_bytes.val ≤ trailerMax) :
    self.trailer_byte byte blank ⦃ r =>
      match r.1 with
      | .Ok st => self.trailer_bytes.val + 1 ≤ trailerMax ∧
          absPhase st = trailerByte blank byte.val ∧ PhaseOk st ∧
          r.2.trailer_bytes.val = self.trailer_bytes.val + 1 ∧ r.2.line_bytes = self.line_bytes
      | .Err _ => trailerMax < self.trailer_bytes.val + 1 ⦄ := by
  unfold chunked.ChunkedDecoder.trailer_byte
  step*
  all_goals (simp only [trailerByte, absPhase, PhaseOk, trailerMax] at *)
  all_goals (try simp_all) <;> (try scalar_tac)

/-- One octet of framing (any phase but chunk data) is one step of the automaton. -/
theorem step_spec (self : chunked.ChunkedDecoder) (byte : Std.U8) (hi : Inv self)
    (hd : ∀ l, self.state ≠ .Data l) :
    self.step byte ⦃ r =>
      match r.1 with
      | .Ok _ => Http1.Chunked.step (abs self) byte.val = some (abs r.2, []) ∧ Inv r.2
      | .Err _ => Http1.Chunked.step (abs self) byte.val = none ⦄ := by
  obtain ⟨state, lb, tb⟩ := self
  obtain ⟨hl, ht, hp⟩ := hi
  unfold chunked.ChunkedDecoder.step
  cases state with
  | Size v d t =>
    obtain ⟨hd', hv⟩ := hp
    step with size_byte_spec
    rename_i self1
    rcases r with st | e <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq,
        WP.spec_ok] at r_post ⊢
    · obtain ⟨h1, h2, h3, h4⟩ := r_post
      simp only at hl ht
      simp [abs, absPhase, Http1.Chunked.step, h1, Inv, h2, h3, h4, ht]
    · simp [abs, absPhase, Http1.Chunked.step, r_post, residual_eq, WP.spec_ok]
  | Data l => exact absurd rfl (hd l)
  | DataEnd c =>
    simp only [abs, absPhase, Http1.Chunked.step, Inv, PhaseOk, size_start_eq] at *
    cases c <;> split_ifs <;> simp_all
  | Trailer b =>
    step with trailer_byte_spec
    rename_i self1
    rcases r with st | e <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq,
        WP.spec_ok] at r_post ⊢
    · obtain ⟨h1, h2, h3, h4, h5⟩ := r_post
      simp only at hl ht
      have h6 : ¬ trailerMax < tb.val + 1 := by omega
      simp [abs, Http1.Chunked.step, ← h2, Inv, h3, h4, h5, hl, h6, h1,
        show absPhase (.Trailer b) = .trailer b from rfl]
    · simp [abs, absPhase, Http1.Chunked.step, r_post, residual_eq, WP.spec_ok]
  | Done => simp [abs, absPhase, Http1.Chunked.step, WP.spec_ok]

/-- The octets' values. -/
def vals (l : List Std.U8) : List Nat := l.map (·.val)

/-- `advance` takes a nonempty prefix of `rest`: the automaton over it reaches the decoder's new
state and gives the octets appended to `out`. -/
theorem advance_spec (self : chunked.ChunkedDecoder) (rest : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (hi : Inv self) (hn : self.state ≠ .Done)
    (hr : 0 < rest.length) (hc : out.length + rest.length ≤ Usize.max) :
    self.advance rest out ⦃ r =>
      match r.1 with
      | .Ok n => 0 < n.val ∧ n.val ≤ rest.length ∧ Inv r.2.1 ∧
          ∃ o, r.2.2.val = out.val ++ o ∧ o.length ≤ n.val ∧
            feed (abs self) (vals rest.val) =
              (feed (abs r.2.1) ((vals rest.val).drop n.val)).map
                fun (t, o', m) => (t, vals o ++ o', m + n.val)
      | .Err _ => feed (abs self) (vals rest.val) = none ⦄ := by
  obtain ⟨b, bs, hrest⟩ : ∃ b bs, rest.val = b :: bs := by
    cases h : rest.val with
    | nil => simp [Slice.length, h] at hr
    | cons b bs => exact ⟨b, bs, rfl⟩
  obtain ⟨state, lb, tb⟩ := self
  unfold chunked.ChunkedDecoder.advance
  cases state
  case Done => exact absurd rfl hn
  case Data left =>
    have hl0 : 0 < left.val := hi.2.2
    simp only
    step*
    subst o_post
    have hlen : rest.len.val = rest.length := Slice.len_val rest
    have htk : take.val = min left.val rest.length := by
      rw [take_post, core.cmp.impls.OrdUsize.min_val, hlen, i_post, r_post]
      have := Slice.length_ineq rest; simp only [Slice.length] at this ⊢; omega
    have htl : t.length = take.val := by
      simp only [Slice.length, o_post1, List.length_take]; simp only [Slice.length] at htk; omega
    have hU : take.val ≤ U64.max := by have := U64.le_max left; rw [U64.max_eq]; omega
    have hext : out.length + t.length ≤ Usize.max := by
      simp only [Slice.length, alloc.vec.Vec.length] at hc htl htk ⊢; omega
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      bind_tc_ok]
    step with extend_spec
    step*
    subst r2_post
    simp only [core.result.Result.map_err_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      bind_tc_ok]
    step*
    all_goals
      have hk0 : 0 < take.val := by simp only [Slice.length] at hr htk; omega
      have hkl : take.val ≤ rest.length := by omega
      have hfeed := feed_data take.val left.val lb.val tb.val (vals rest.val) hk0 (by omega)
        (by simp only [vals, List.length_map]; exact hkl)
      have hvt : (vals rest.val).take take.val = vals t.val := by simp [vals, o_post1, List.map_take]
      obtain ⟨hl, ht, -⟩ := hi
    · rename_i h0
      have hkt : take.val = left.val := by have := congrArg UScalar.val h0; simp at this; omega
      refine ⟨hk0, hkl, ⟨hl, ht, trivial⟩, t.val, out1_post, by simp [htl], ?_⟩
      rw [show abs ⟨.Data left, lb, tb⟩ = ⟨.data left.val, lb.val, tb.val⟩ from rfl, hfeed, hvt]
      simp only [hkt, ite_true, abs, absPhase]
    · rename_i h0
      have hkt : take.val ≠ left.val := by
        intro h; apply h0; apply UScalar.eq_of_val_eq; simp [left1_post, r2_post1, h]
      refine ⟨hk0, hkl, ⟨hl, ht, by simp [PhaseOk, left1_post, r2_post1]; omega⟩, t.val, out1_post,
        by simp [htl], ?_⟩
      rw [show abs ⟨.Data left, lb, tb⟩ = ⟨.data left.val, lb.val, tb.val⟩ from rfl, hfeed, hvt]
      simp only [hkt, ite_false, abs, absPhase, left1_post, r2_post1]
  all_goals
    simp only [core.slice.Slice.first, hrest, List.head?_cons, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok]
    have hs := step_spec _ b hi (by simp)
    step with hs
    rcases r1 with _ | e <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, residual_eq,
        WP.spec_ok] at *
    · obtain ⟨hs1, hi'⟩ := r1_post
      refine ⟨by simp, by simp [Slice.length, hrest], hi', [], by simp, by simp, ?_⟩
      simp only [vals, List.map_cons]
      rw [feed_cons _ _ _ (by simp [abs, absPhase]), hs1]
      simp
    · simp only [vals, List.map_cons]
      rw [feed_cons _ _ _ (by simp [abs, absPhase]), r1_post]

@[step] theorem is_done_spec (self : chunked.ChunkedDecoder) :
    self.is_done ⦃ b => (b = true ↔ self.state = .Done) ⦄ := by
  unfold chunked.ChunkedDecoder.is_done; split <;> simp_all [WP.spec_ok]

/-- What the loop keeps: the bytes before `index` were fed to the automaton from `d0`'s state,
which reached `self`'s and appended `o` to `out0`. -/
def LoopInv (d0 : chunked.ChunkedDecoder) (input : Slice Std.U8) (out0 : alloc.vec.Vec Std.U8)
    (self : chunked.ChunkedDecoder) (out : alloc.vec.Vec Std.U8) (index : Nat) : Prop :=
  index ≤ input.length ∧ Inv self ∧ ∃ o, out.val = out0.val ++ o ∧ o.length ≤ index ∧
    feed (abs d0) (vals input.val) =
      (feed (abs self) ((vals input.val).drop index)).map
        fun (t, o', m) => (t, vals o ++ o', m + index)

theorem decode_loop_spec (d0 : chunked.ChunkedDecoder) (input : Slice Std.U8)
    (out0 : alloc.vec.Vec Std.U8) (self : chunked.ChunkedDecoder) (out : alloc.vec.Vec Std.U8)
    (index : Std.Usize) (hinv : LoopInv d0 input out0 self out index.val)
    (hc : out0.length + input.length ≤ Usize.max) :
    chunked.ChunkedDecoder.decode_loop self input out index ⦃ r =>
      match r.1 with
      | .Ok n => n.val ≤ input.length ∧ Inv r.2.1 ∧ ∃ o, r.2.2.val = out0.val ++ o ∧
          feed (abs d0) (vals input.val) = some (abs r.2.1, vals o, n.val)
      | .Err _ => feed (abs d0) (vals input.val) = none ⦄ := by
  unfold chunked.ChunkedDecoder.decode_loop
  apply loop.spec_decr_nat
    (fun (p : chunked.ChunkedDecoder × alloc.vec.Vec Std.U8 × Std.Usize) =>
      input.length - p.2.2.val)
    (fun p => LoopInv d0 input out0 p.1 p.2.1 p.2.2.val)
  · rintro ⟨cur, buf, idx⟩ ⟨hidx, hi, o, ho, hol, hf⟩
    simp only at hidx hi ho hol hf ⊢
    unfold chunked.ChunkedDecoder.decode_loop.body
    have hvl : (vals input.val).length = input.length := by simp [vals]
    step*
    -- The body ended: the automaton takes nothing more after it.
    · rename_i hd
      have hd' : (abs cur).phase = .done := by simp [abs, absPhase, b_post.mp hd]
      rw [feed_done _ _ hd'] at hf
      exact ⟨hidx, hi, o, ho, by simpa using hf⟩
    -- One `advance` over the rest.
    · rename_i hd
      have hnd : cur.state ≠ .Done := fun h => hd (b_post.mpr h)
      subst o_post
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        bind_tc_ok]
      have hlt : idx.val < input.length := by scalar_tac
      have htl : t.length = input.length - idx.val := by simp [Slice.length, o_post1]
      have hvt : vals t.val = (vals input.val).drop idx.val := by simp [vals, o_post1, List.map_drop]
      have h1 : buf.val.length = out0.val.length + o.length := by rw [ho]; simp
      have h2 : t.val.length = input.val.length - idx.val := by simp [o_post1]
      have hpos : 0 < t.length := by simp only [Slice.length] at hlt ⊢; omega
      have hcap : buf.length + t.length ≤ Usize.max := by
        simp only [alloc.vec.Vec.length, Slice.length] at hc hlt hol ⊢; omega
      step with advance_spec
      rcases r1 with n | e <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
          residual_eq] at r1_post ⊢
      · obtain ⟨hn0, hnl, hi1, o2, ho2, ho2l, hf2⟩ := r1_post
        step*
        refine ⟨⟨by scalar_tac, hi1, o ++ o2, by rw [ho2, ho]; simp, by simp; scalar_tac, ?_⟩,
          by scalar_tac⟩
        have hdrop : (vals input.val).drop index1.val = (vals t.val).drop n.val := by
          rw [hvt, List.drop_drop, index1_post]
        rw [hf, ← hvt, hf2, hdrop]
        generalize feed (abs self1) (List.drop n.val (vals t.val)) = z
        rcases z with _ | ⟨s1, o3, m⟩
        · rfl
        · simp only [Option.map_some, vals, List.map_append, List.append_assoc, index1_post]
          rw [Nat.add_assoc, Nat.add_comm n.val]
      · simp only [WP.spec_ok]
        rw [hf, ← hvt, r1_post]; rfl
    -- The input ran out.
    · have he : idx.val = input.length := by scalar_tac
      rw [he, show (vals input.val).drop input.length = [] by simp [vals], feed_nil] at hf
      exact ⟨hidx, hi, o, ho, by simpa [he] using hf⟩
  · exact hinv

/-- A new decoder is the automaton's start, before the first chunk. -/
theorem new_spec : chunked.ChunkedDecoder.new ⦃ d => abs d = init ∧ Inv d ⦄ := by
  simp [chunked.ChunkedDecoder.new, WP.spec_ok, abs, absPhase, init, Inv, PhaseOk, size_start_eq,
    lineMax, trailerMax, digitsMax]

/-- **`decode` is the automaton.** From any state the decoder reaches, with room in `out` for the
input, `decode` fails exactly when the automaton meets an octet it can't take before the body
ends. Otherwise it takes the octets the automaton reads, up to the body's end or all of them,
appends the data octets the automaton gives, and stops in the automaton's state. -/
theorem decode_spec (self : chunked.ChunkedDecoder) (input : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (hi : Inv self) (hc : out.length + input.length ≤ Usize.max) :
    self.decode input out ⦃ r =>
      match r.1 with
      | .Ok n => Inv r.2.1 ∧ ∃ o, r.2.2.val = out.val ++ o ∧
          feed (abs self) (vals input.val) = some (abs r.2.1, vals o, n.val)
      | .Err _ => feed (abs self) (vals input.val) = none ⦄ := by
  unfold chunked.ChunkedDecoder.decode
  apply WP.spec_mono (decode_loop_spec self input out self out 0#usize ?_ hc)
  · rintro ⟨r, d, o⟩ h
    rcases r with n | e
    · exact ⟨h.2.1, h.2.2⟩
    · exact h
  · refine ⟨by simp, hi, [], by simp, by simp, ?_⟩
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    simp only [vals, List.map_nil, List.nil_append, h0, Nat.add_zero, List.drop_zero]
    have hid : (fun x : St × List Nat × Nat => (x.1, x.2.1, x.2.2)) = id := by
      funext ⟨a, b, c⟩; rfl
    rw [hid, Option.map_id]; rfl

end http1
