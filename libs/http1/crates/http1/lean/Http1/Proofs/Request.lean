/-
`write_chunk` and `write_request_head` against `Http1/Spec/Request.lean`.

`write_chunk` writes one chunk that the chunked decoder of `Proofs/Chunked.lean` reads back to
exactly its data (`write_chunk_spec`, `write_chunk_decodes`); with the last chunk, a body of
chunks decodes to its pieces in order (`feed_body`). `write_request_head` writes the
specification's head after `out`, or returns its refusal and leaves `out` as it was
(`write_request_head_spec`).
-/
import Http1.Proofs.Framing
import Http1.Spec.Request
open Aeneas Aeneas.Std Result

namespace Http1.Request
open Http1.Chunked

/-! ## The chunked body, as octets -/
theorem hex_hexChar : ∀ d, d < 16 → hex (hexChar d) = some d := by decide

theorem hexVals_lt (n : Nat) : ∀ d ∈ hexVals n, d < 16 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hexVals_eq]
    split_ifs with h
    · simpa using h
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact ih (n / 16) (by omega) d hd
      · simp at hd; omega

theorem hexVals_value (n : Nat) : (hexVals n).foldl (fun a b => 16 * a + b) 0 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hexVals_eq]
    split_ifs with h
    · simp
    · rw [List.foldl_append, ih (n / 16) (by omega)]
      simp; omega

theorem hexVals_length (n k : Nat) (h : n < 16 ^ k) (hk : 1 ≤ k) : (hexVals n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [hexVals_eq]
    split_ifs with h1
    · simp
    · rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simp at h; omega
      · simp only [List.length_append, List.length_singleton]
        have : n / 16 < 16 ^ k := by rw [Nat.pow_succ] at h; omega
        have := ih (n / 16) this hk'
        omega

theorem hexVals_ne (n : Nat) : hexVals n ≠ [] := by
  rw [hexVals_eq]; split_ifs <;> simp

theorem feed_digits (D : List Nat) (hD : ∀ x ∈ D, x < 16) (v d c t e f : Nat) (rest : List Nat)
    (hd : d + D.length ≤ digitsMax) (hc : c + D.length ≤ lineMax) :
    feed ⟨.size v d .digits, c, t, e, f⟩ (D.map hexChar ++ rest) =
      (feed ⟨.size (D.foldl (fun a b => 16 * a + b) v) (d + D.length) .digits, c + D.length, t, e,
        f⟩ rest).map fun (s, o, n) => (s, o, n + D.length) := by
  induction D generalizing v d c with
  | nil => simp
  | cons x D ih =>
    simp only [List.map_cons, List.cons_append]
    rw [feed_cons _ _ _ (by simp)]
    simp only [List.length_cons] at hd hc
    have hx := hex_hexChar x (hD x (by simp))
    have h1 : ¬ lineMax < c + 1 := by omega
    have h2 : ¬ digitsMax ≤ d := by omega
    simp only [step, sizeByte, h1, ite_false, hx, h2, Option.map_some]
    rw [ih (fun y hy => hD y (by simp [hy])) (16 * v + x) (d + 1) (c + 1) (by omega) (by omega)]
    simp only [List.foldl_cons, List.length_cons, Option.map_map, Function.comp_def,
      List.nil_append]
    have e1 : d + 1 + D.length = d + (D.length + 1) := by omega
    have e2 : c + 1 + D.length = c + (D.length + 1) := by omega
    rw [e1, e2]
    congr 1

theorem hex_cr : hex 13 = none := by decide

/-- **A written chunk reads back to its data.** Between chunks, the decoder reads the chunk of
non-empty data whose length has at most 16 hex digits to exactly that data, and stops between
chunks again. -/
theorem feed_chunk (data rest : List Nat) (e f : Nat) (hn : data ≠ []) (hl : data.length < 2 ^ 64)
    (he : e ≤ extensionMax) :
    feed (between e f) (chunk data ++ rest) =
      (feed (between e f) rest).map fun (s, o, n) => (s, data ++ o, n + (chunk data).length) := by
  have hk1 := hexVals_length data.length 16 (by simpa using hl) (by omega)
  have hlen0 : data.length ≠ 0 := by simpa using hn
  have hne := hexVals_ne data.length
  have hk0 : 1 ≤ (hexVals data.length).length := by
    cases h : hexVals data.length with
    | nil => exact absurd h hne
    | cons _ _ => simp
  simp only [chunk, hn, ite_false, List.append_assoc]
  unfold between
  rw [feed_digits _ (hexVals_lt _) 0 0 0 0 e f _ (by simp [digitsMax]; omega)
    (by simp [lineMax]; omega)]
  rw [hexVals_value]
  generalize hk : (hexVals data.length).length = k at *
  simp only [List.cons_append, Nat.zero_add]
  rw [feed_cons _ _ _ (by simp)]
  have h1 : ¬ lineMax < k + 1 := by simp [lineMax]; omega
  have h2 : k ≠ 0 := by omega
  have h3 : ¬ extensionMax < e := by omega
  simp [step, sizeByte, h1, hex_cr, h2, extensionByte, inExtension, h3, lineNext, isSpace]
  rw [feed_cons _ _ _ (by simp)]
  have h4 : ¬ lineMax < k + 1 + 1 := by simp [lineMax]; omega
  simp [step, sizeByte, h4, lineEnd, hlen0]
  rw [feed_data data.length data.length 0 0 e f _ (by omega) (le_refl _) (by simp)]
  simp only [ite_true, List.drop_left, List.take_left]
  rw [feed_cons _ _ _ (by simp)]
  simp only [step, ite_true, Option.map_some, List.nil_append]
  rw [feed_cons _ _ _ (by simp)]
  simp [step, Option.map_map, Function.comp_def]
  rw [hk]
  congr 1
  funext ⟨s, o, n⟩
  simp only [Prod.mk.injEq, true_and]
  omega

theorem lastChunk_eq : lastChunk = [48, 13, 10, 13, 10] := by decide

/-- **The last chunk ends the body.** Between chunks, the decoder reads `0\r\n\r\n` as the last
chunk and an empty trailer section, gives no data and stops at the body's end, leaving what
follows. -/
theorem feed_last (rest : List Nat) (e f : Nat) (he : e ≤ extensionMax) :
    feed (between e f) (lastChunk ++ rest) = some (⟨.done, 0, 2, e, f⟩, [], 5) := by
  have h3 : ¬ extensionMax < e := by omega
  rw [lastChunk_eq]
  simp only [List.cons_append, List.nil_append, between]
  rw [feed_cons _ _ _ (by simp)]
  simp [step, sizeByte, lineMax, digitsMax, show hex 48 = some 0 from by decide]
  rw [feed_cons _ _ _ (by simp)]
  simp [step, sizeByte, lineMax, hex_cr, extensionByte, inExtension, h3, lineNext, isSpace]
  rw [feed_cons _ _ _ (by simp)]
  simp [step, sizeByte, lineMax, lineEnd]
  rw [feed_cons _ _ _ (by simp)]
  simp [step, trailerMax, trailerByte, fieldNext]
  rw [feed_cons _ _ _ (by simp)]
  simp [step, trailerMax, trailerByte, feed_done]

/-- **A written chunked body reads back to its data.** Between chunks, the decoder reads the
chunks of pieces of data, each with a length of at most 16 hex digits, and the last chunk, to
exactly the pieces' data in order, takes every octet of the body and none after it, and stops at
the body's end. -/
theorem feed_body (pieces : List (List Nat)) (rest : List Nat) (e f : Nat)
    (hp : ∀ p ∈ pieces, p.length < 2 ^ 64) (he : e ≤ extensionMax) :
    feed (between e f) (chunkedBody pieces ++ rest) =
      some (⟨.done, 0, 2, e, f⟩, pieces.flatten, (chunkedBody pieces).length) := by
  induction pieces with
  | nil =>
    have := feed_last rest e f he
    simp only [chunkedBody, List.map_nil, List.flatten_nil, List.nil_append] at this ⊢
    rw [this, lastChunk_eq]; rfl
  | cons p ps ih =>
    have ih := ih (fun q hq => hp q (by simp [hq]))
    simp only [chunkedBody, List.map_cons, List.flatten_cons, List.append_assoc] at ih ⊢
    by_cases h : p = []
    · subst h; simpa [chunk] using ih
    · rw [feed_chunk p _ e f h (hp p (by simp)) he, ih]
      simp only [Option.map_some, List.length_append]
      congr 3; omega

/-- From the decoder's first state. -/
theorem feed_body_init (pieces : List (List Nat)) (rest : List Nat)
    (hp : ∀ p ∈ pieces, p.length < 2 ^ 64) :
    feed init (chunkedBody pieces ++ rest) =
      some (⟨.done, 0, 2, 0, 0⟩, pieces.flatten, (chunkedBody pieces).length) :=
  feed_body pieces rest 0 0 hp (by simp [extensionMax])

end Http1.Request

/-! ## `write_chunk` -/

namespace http1
open Http1.Chunked Http1.Request frame

namespace req

/-- The `w` hex digits of `n` modulo `16 ^ w`, most significant first. -/
def pad : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => pad w (n / 16) ++ [n % 16]

theorem pad_length (w n : Nat) : (pad w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [pad, ih]

theorem pad_front (w n : Nat) : pad (w + 1) n = (n / 16 ^ w % 16) :: pad w n := by
  induction w generalizing n with
  | zero => simp [pad]
  | succ w ih =>
    rw [pad, ih (n / 16), pad, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rfl

theorem pad_hexVals (w n : Nat) (hw : 1 ≤ w) (h1 : 16 ^ (w - 1) ≤ n) (h2 : n < 16 ^ w) :
    pad w n = hexVals n := by
  induction w generalizing n with
  | zero => omega
  | succ w ih =>
    rw [hexVals_eq]
    rcases Nat.eq_zero_or_pos w with rfl | hw'
    · simp at h2; simp [pad, h2, Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2]
    · have h16 : ¬ n < 16 := by
        have : 16 ≤ 16 ^ w := by
          calc 16 = 16 ^ 1 := rfl
            _ ≤ 16 ^ w := Nat.pow_le_pow_right (by omega) hw'
        simp at h1; omega
      simp only [h16, ite_false, pad]
      rw [ih (n / 16) hw']
      · rw [Nat.le_div_iff_mul_le (by omega)]
        have : 16 ^ (w - 1) * 16 = 16 ^ w := by
          rw [← Nat.pow_succ]; congr 1; omega
        simp at h1; omega
      · rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]; exact h2

theorem hex_digits_get : ∀ i : Nat, i < 16 →
    (request.HEX_DIGITS.val[i]?).map (·.val) = some (hexChar i) := by
  unfold request.HEX_DIGITS
  decide

/-- The chunk-size line as the loop leaves it: CRs before `start`, the low `16 - start` hex
digits of the length, and two CRs. -/
def LineAt (L : Nat) (line : Array Std.U8 18#usize) (start : Nat) : Prop :=
  vals line.val = List.replicate start 13 ++ (pad (16 - start) L).map hexChar ++ [13, 13]

theorem set_front (start : Nat) (x : Nat) (X : List Nat) (h : 0 < start) :
    (List.replicate start 13 ++ X).set (start - 1) x =
      List.replicate (start - 1) 13 ++ x :: X := by
  obtain ⟨k, rfl⟩ : ∃ k, start = k + 1 := ⟨start - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [List.replicate_succ', List.append_assoc, List.set_append_right _ _ (by simp)]
  simp

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    List.set_opt l i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons y l ih =>
    cases i with
    | zero => simp [List.set_opt]
    | succ i => simp [List.set_opt, ih]

theorem vals_set (l : List Std.U8) (i : Nat) (x : Std.U8) :
    vals (l.set i x) = (vals l).set i x.val := by
  simp [vals, List.map_set]

@[step] theorem get_mut_spec {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i
      ⦃ (o : Option T) (back : Option T → Slice T) => o = s.val[i.val]? ∧ back = s.set_opt i ⦄ := by
  simp [core.slice.Slice.get_mut, WP.spec_ok]

theorem write_chunk_loop_spec (L : Nat) (hL : 0 < L) (hL2 : L < 2 ^ 64)
    (line : Array Std.U8 18#usize) (start rest : Std.Usize) (h1 : start.val ≤ 16)
    (h2 : LineAt L line start.val) (h3 : rest.val = L / 16 ^ (16 - start.val))
    (h4 : start.val < 16 → 16 ^ (15 - start.val) ≤ L) :
    request.write_chunk_loop line start rest ⦃ r =>
      r.2.val < 16 ∧ 16 - r.2.val = (hexVals L).length ∧
      vals r.1.val = List.replicate r.2.val 13 ++ (hexVals L).map hexChar ++ [13, 13] ⦄ := by
  unfold request.write_chunk_loop
  apply loop.spec_decr_nat (fun p : Array Std.U8 18#usize × Std.Usize × Std.Usize => p.2.1.val)
    (fun p => p.2.1.val ≤ 16 ∧ LineAt L p.1 p.2.1.val ∧ p.2.2.val = L / 16 ^ (16 - p.2.1.val) ∧
      (p.2.1.val < 16 → 16 ^ (15 - p.2.1.val) ≤ L))
  · rintro ⟨ln, st, rs⟩ ⟨g1, g2, g3, g4⟩
    simp only at g1 g2 g3 g4
    unfold request.write_chunk_loop.body
    simp only
    by_cases hr : rs > 0#usize
    · rw [if_pos hr]
      by_cases hs : st > 0#usize
      · rw [if_pos hs]
        step as ⟨st1, hst1⟩
        have hlen : ln.val.length = 18 := by simp
        have hst18 : st1.val < 18 := by scalar_tac
        obtain ⟨x, hx⟩ : ∃ x, (Array.to_slice ln).val[st1.val]? = some x :=
          get_some (by simp [Array.to_slice]; omega)
        have hrs : (rs &&& 15#usize).val = rs.val % 16 := by
          simp only [UScalar.val_and]
          have : (15#usize).val = 2 ^ 4 - 1 := rfl
          rw [this, Nat.and_two_pow_sub_one_eq_mod]
        have hr16 : rs.val % 16 < 16 := Nat.mod_lt _ (by omega)
        obtain ⟨d, hd, hdv⟩ : ∃ d, request.HEX_DIGITS.val[rs.val % 16]? = some d ∧
            d.val = hexChar (rs.val % 16) := by
          have := hex_digits_get _ hr16
          cases h : request.HEX_DIGITS.val[rs.val % 16]? with
          | none => rw [h] at this; cases this
          | some d => rw [h] at this; exact ⟨d, rfl, by simpa using this⟩
        step as ⟨sl, back, hsl, hback⟩
        step as ⟨o, gb, ho, hgb⟩
        have tv : ∀ {n : Std.Usize} (v : Array Std.U8 n), (Array.to_slice v).val = v.val :=
          fun v => by simp [Array.to_slice]
        rw [hsl, ← tv, hx] at ho
        subst ho
        simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
          core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq, tv, hrs, hd]
        step as ⟨rs1, hrs1, hrs2⟩
        · cases System.Platform.numBits_eq <;> simp_all
        · have hst : st1.val < st.val := by omega
          refine ⟨by omega, ?_, ?_, ?_, hst⟩
          · unfold LineAt at g2 ⊢
            rw [hback, hgb, Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, hsl])]
            rw [Slice.set_opt_val_eq, set_opt_some, hsl, vals_set, g2, hst1, hdv]
            rw [List.append_assoc, set_front _ _ _ (by omega)]
            have e1 : 16 - (st.val - 1) = (16 - st.val) + 1 := by omega
            rw [e1, pad_front, ← g3]
            simp
          · rw [hrs1, Nat.shiftRight_eq_div_pow, g3]
            have e1 : 16 - st1.val = (16 - st.val) + 1 := by omega
            rw [e1, Nat.pow_succ, Nat.div_div_eq_div_mul]
            rfl
          · intro _
            have e1 : 15 - st1.val = 16 - st.val := by omega
            rw [e1]
            have : 0 < rs.val := by scalar_tac
            rw [g3] at this
            exact (Nat.div_pos_iff.mp this).2
      · rw [if_neg hs]
        have hs0 : st.val = 0 := by scalar_tac
        exfalso
        have : 0 < rs.val := by scalar_tac
        rw [g3, hs0, Nat.div_pos_iff] at this
        have : L < 16 ^ (16 - 0) := by simpa using hL2
        omega
    · rw [if_neg hr]
      have hr0 : rs.val = 0 := by scalar_tac
      rw [g3, Nat.div_eq_zero_iff] at hr0
      simp only [WP.spec_ok]
      have hlt : L < 16 ^ (16 - st.val) := by
        rcases hr0 with h | h
        · simp at h
        · exact h
      have hst : st.val < 16 := by
        by_contra hc
        have : st.val = 16 := by omega
        rw [this] at hlt; simp at hlt; omega
      have hp := pad_hexVals (16 - st.val) L (by omega) (by
        have := g4 hst; have e : 16 - st.val - 1 = 15 - st.val := by omega
        rw [e]; exact this) hlt
      refine ⟨hst, ?_, ?_⟩
      · rw [← hp, pad_length]
      · unfold LineAt at g2; rw [g2, hp]
  · exact ⟨h1, h2, h3, h4⟩

theorem hex_places_spec (hw : System.Platform.numBits = 64) :
    request.HEX_PLACES ⦃ x => x.val = 16 ⦄ := by
  unfold request.HEX_PLACES
  step*

theorem vals_length (l : List Std.U8) : (vals l).length = l.length := by simp [vals]

/-- **`write_chunk` writes the chunk of its data.** On a target whose `usize` has 64 bits, with
room in `out`, `write_chunk` appends to `out` exactly `chunk data`: nothing for no data, else
the length in uppercase hex without leading zeros, CRLF, the data and CRLF. -/
theorem write_chunk_spec (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8)
    (hw : System.Platform.numBits = 64)
    (hroom : out.length + (chunk (vals data.val)).length ≤ Usize.max) :
    request.write_chunk out data ⦃ o => vals o.val = vals out.val ++ chunk (vals data.val) ⦄ := by
  unfold request.write_chunk
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases h0 : data.length = 0
  · have : data.val = [] := List.eq_nil_of_length_eq_zero h0
    simp [h0, this, WP.spec_ok, chunk, vals]
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, hw]
    have hdl : data.length ≤ Usize.max := Slice.length_ineq data
    set L := data.length with hLdef
    have hL : 0 < L := by omega
    have hL2 : L < 2 ^ 64 := by omega
    apply WP.spec_bind (hex_places_spec hw)
    intro start hstart
    have hrep : LineAt L (Array.repeat 18#usize 13#u8) start.val := by
      unfold LineAt; rw [hstart]; simp [vals, pad]
    apply WP.spec_bind (write_chunk_loop_spec L hL hL2 _ start (Slice.len data) (by omega) hrep
      (by rw [Slice.len_val, hstart]; simp; rfl) (by omega))
    rintro ⟨line1, start1⟩ ⟨g1, g2, g3⟩
    simp only at g1 g2 g3
    step as ⟨digits, hdig⟩
    have hk := hexVals_length L 16 (by simpa using hL2) (by omega)
    have hdg : digits.val = (hexVals L).length := by omega
    have h16 : digits ≤ core.convert.num.FromUsizeU8.from chunked.CHUNK_SIZE_DIGITS_MAX := by
      have := core.convert.num.FromUsizeU8.from_val_eq chunked.CHUNK_SIZE_DIGITS_MAX
      have h' : chunked.CHUNK_SIZE_DIGITS_MAX.val = 16 := by
        unfold chunked.CHUNK_SIZE_DIGITS_MAX; rfl
      scalar_tac
    rw [show lift (core.convert.num.FromUsizeU8.from chunked.CHUNK_SIZE_DIGITS_MAX) =
      ok (core.convert.num.FromUsizeU8.from chunked.CHUNK_SIZE_DIGITS_MAX) from rfl]
    simp only [massert, show digits > 0#usize from by scalar_tac, h16, ite_true, bind_ok]
    step as ⟨sl, back, hsl, hback⟩
    step as ⟨i1, hi1⟩
    step as ⟨o, gb, ho, hgb⟩
    have hlen1 : line1.val.length = 18 := by simp
    obtain ⟨x, hx⟩ : ∃ x, sl.val[i1.val]? = some x := get_some (by rw [hsl]; omega)
    rw [ho, hx]
    simp only
    have tv : ∀ {n : Std.Usize} (v : Array Std.U8 n), (Array.to_slice v).val = v.val :=
      fun v => by simp [Array.to_slice]
    have hne : vals data.val ≠ [] := by
      intro h; apply h0; rw [hLdef, Slice.length, ← vals_length, h]; rfl
    have hvl : (vals data.val).length = L := by rw [vals_length]
    have hch : chunk (vals data.val) =
        (hexVals L).map hexChar ++ [13, 10] ++ vals data.val ++ [13, 10] := by
      simp [chunk, hne, hvl]
    rw [hch] at hroom ⊢
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hroom
    set H := (hexVals L).map hexChar with hH
    have hHl : H.length = (hexVals L).length := by simp [hH]
    have hline2 : vals (back (gb (some 10#u8))).val = List.replicate start1.val 13 ++ H ++ [13, 10] := by
      rw [hback, hgb, Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, hsl])]
      rw [Slice.set_opt_val_eq, set_opt_some, hsl, vals_set, g3, hi1, hstart]
      rw [List.append_assoc, List.set_append_right _ _ (by simp; omega)]
      simp only [List.length_append, List.length_replicate]
      have e : 16 + 1 - start1.val = H.length + 1 := by omega
      rw [e, List.set_append_right _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left, List.append_assoc]
      rfl
    simp only [bind_ok, lift]
    have hl2 : start1.val ≤ (Array.to_slice (back (gb (some 10#u8)))).length := by
      simp [Slice.length, tv]; omega
    apply WP.spec_bind (get_from_spec _ start1 hl2)
    rintro o1 ⟨t, rfl, ht⟩
    rw [unwrap_some]
    simp only [bind_ok]
    have htv : vals t.val = H ++ [13, 10] := by
      rw [ht, tv]
      have : vals ((back (gb (some 10#u8))).val.drop start1.val) =
          (vals (back (gb (some 10#u8))).val).drop start1.val := by simp [vals, List.map_drop]
      rw [this, hline2, List.append_assoc, List.drop_left' (by simp)]
    have htl : t.length = H.length + 2 := by
      rw [Slice.length, ← vals_length, htv]; simp
    have hdL : data.val.length = L := rfl
    have htL : t.val.length = H.length + 2 := htl
    have hvd : (vals data.val).length = data.val.length := vals_length _
    apply WP.spec_bind (extend_spec out t (by
      simp only [alloc.vec.Vec.length, Slice.length] at hroom ⊢; omega))
    intro out1 hout1
    apply WP.spec_bind (extend_spec out1 data (by
      simp only [alloc.vec.Vec.length, Slice.length, hout1, List.length_append] at hroom ⊢
      omega))
    intro out2 hout2
    apply WP.spec_mono (extend_spec out2 _ (by
      simp only [alloc.vec.Vec.length, Slice.length, hout1, hout2, List.length_append] at hroom ⊢
      simp only [tv, Array.make]
      simp
      omega))
    intro o ho
    rw [ho, hout2, hout1]
    simp only [vals, List.map_append] at htv ⊢
    rw [htv]
    simp [tv, Array.make, vals]

/-- **The chunk `write_chunk` writes reads back to its data.** On a 64-bit target, with room in
`out`, `write_chunk` appends octets that the decoder's automaton, between chunks, reads to
exactly `data`, stopping between chunks again before whatever follows. -/
theorem write_chunk_reads_back (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8)
    (hw : System.Platform.numBits = 64)
    (hroom : out.length + (chunk (vals data.val)).length ≤ Usize.max) :
    request.write_chunk out data ⦃ o => ∃ c, vals o.val = vals out.val ++ c ∧
      ∀ e f rest, e ≤ extensionMax → feed (between e f) (c ++ rest) =
        (feed (between e f) rest).map fun (s, d, n) => (s, vals data.val ++ d, n + c.length) ⦄ := by
  apply WP.spec_mono (write_chunk_spec out data hw hroom)
  intro o ho
  refine ⟨_, ho, fun e f rest he => ?_⟩
  by_cases hn : vals data.val = []
  · simp only [hn, chunk, ite_true, List.nil_append, List.length_nil, Nat.add_zero]
    cases feed (between e f) rest <;> rfl
  · have hl : (vals data.val).length < 2 ^ 64 := by
      have := Slice.length_ineq data
      have hm : Usize.max < 2 ^ 64 := by simp [Usize.max, Usize.numBits, hw]
      rw [vals_length]; omega
    exact feed_chunk _ rest e f hn hl he

/-- `write_last_chunk`, which the extraction leaves out, as its documented octets: it appends
`0\r\n\r\n`. -/
def writeLastChunk (out : List Nat) : List Nat := out ++ lastChunk

/-- **A body written by `write_chunk` and `write_last_chunk` decodes to its data.** For octets
`w` that are `out` followed by the chunks of `pieces`, as `write_chunk_spec` gives them one call
at a time, and then the last chunk, a new decoder's `decode` over the body and whatever follows
returns `Ok`, appends exactly the pieces' data in order, takes exactly the body's octets and
ends at the body's end. -/
theorem written_body_decodes (pieces : List (List Nat)) (rest : List Nat) (w : List Nat)
    (out0 : List Nat) (hwr : w = out0 ++ (pieces.map chunk).flatten)
    (hp : ∀ p ∈ pieces, p.length < 2 ^ 64)
    (input : Slice Std.U8) (hin : vals input.val = (writeLastChunk w).drop out0.length ++ rest)
    (out : alloc.vec.Vec Std.U8) (hc : out.length + input.length ≤ Usize.max) :
    (do let d ← chunked.ChunkedDecoder.new; d.decode input out) ⦃ r =>
      ∃ n, r.1 = .Ok n ∧ n.val = (chunkedBody pieces).length ∧ (abs r.2.1).phase = .done ∧
        ∃ o, r.2.2.val = out.val ++ o ∧ vals o = pieces.flatten ⦄ := by
  apply WP.spec_bind new_spec
  rintro d ⟨hd, hi⟩
  apply WP.spec_mono (decode_spec d input out hi hc)
  rintro ⟨r, d', o'⟩ h
  have hbody : vals input.val = chunkedBody pieces ++ rest := by
    rw [hin, writeLastChunk, hwr, List.append_assoc, List.drop_left]; rfl
  rw [hd, hbody, feed_body_init pieces rest hp] at h
  rcases r with n | e
  · obtain ⟨-, o, ho, hf⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    exact ⟨n, rfl, h3.symm, by rw [← h1], o, ho, h2.symm⟩
  · simp at h

theorem token_byte_spec (b : Std.U8) : head.is_token_byte b ⦃ r => r = isTchar b.val ⦄ := by
  unfold head.is_token_byte
  simp only [core.num.U8.is_ascii_alphanumeric, bind_ok]
  split_ifs with h
  · simp only [WP.spec_ok]
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [isTchar, h1, h2]
  · split
    all_goals first
      | (simp only [WP.spec_ok]; decide)
      | skip
    rename_i n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15
    have hv : ∀ {m : Std.U8} {k : Nat}, m.val = k → (b = m → False) → b.val ≠ k :=
      fun hm h e => h (UScalar.eq_of_val_eq (by rw [e, hm]))
    have := hv (k := 33) rfl n1
    have := hv (k := 35) rfl n2
    have := hv (k := 36) rfl n3
    have := hv (k := 37) rfl n4
    have := hv (k := 38) rfl n5
    have := hv (k := 39) rfl n6
    have := hv (k := 42) rfl n7
    have := hv (k := 43) rfl n8
    have := hv (k := 45) rfl n9
    have := hv (k := 46) rfl n10
    have := hv (k := 94) rfl n11
    have := hv (k := 95) rfl n12
    have := hv (k := 96) rfl n13
    have := hv (k := 124) rfl n14
    have := hv (k := 126) rfl n15
    simp only [decide_eq_true_eq, not_or, not_and, not_le] at h
    simp only [WP.spec_ok]
    simp [isTchar]
    omega

theorem field_value_byte_spec (b : Std.U8) :
    request.is_field_value_byte b ⦃ r => r = isFieldByte b.val ⦄ := by
  unfold request.is_field_value_byte
  have hb := b.hBounds
  split_ifs with h1 h2
  · simp [WP.spec_ok, isFieldByte, h1]
  · have h1' : b.val ≠ 9 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have h2' : 32 ≤ b.val := by scalar_tac
    simp only [WP.spec_ok]
    by_cases h3 : b = 127#u8
    · have : b.val = 127 := by rw [h3]; rfl
      simp [h3, isFieldByte, this]
    · have h3' : b.val ≠ 127 := fun e => h3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have : b.val < 256 := by scalar_tac
      have hne : (b != 127#u8) = true := by simp [bne, h3]
      rw [hne]
      simp [isFieldByte]
      omega
  · have h1' : b.val ≠ 9 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have h2' : b.val < 32 := by scalar_tac
    simp [WP.spec_ok, isFieldByte, h1']
    omega

/-- A loop that reads each octet of `s` from `i` on, while `f` holds of it: whether all do. -/
theorem all_with_spec (f : Std.U8 → Result Bool) (P : Nat → Bool)
    (hf : ∀ b, f b ⦃ r => r = P b.val ⦄) (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ s.length) :
    loop (fun at1 => do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s at1
      match o with
      | none => ok (ControlFlow.done true)
      | some byte => do
        let b ← f byte
        if b then do
          let at2 ← at1 + 1#usize
          ok (ControlFlow.cont at2)
        else ok (ControlFlow.done false)) i ⦃ r => r = ((vals s.val).drop i.val).all P ⦄ := by
  apply all_loop s P _ i hi
  intro j hj
  apply WP.spec_bind (get_at_spec _ _)
  intro o ho
  rcases o with _ | byte
  · simp only [WP.spec_ok]
    left
    have := List.getElem?_eq_none_iff.mp ho.symm
    simp only [Slice.length] at hj ⊢
    exact ⟨trivial, by omega⟩
  · have hlt : j.val < s.length := (List.getElem?_eq_some_iff.mp ho.symm).1
    simp only
    apply WP.spec_bind (hf byte)
    intro b hb
    subst hb
    split_ifs with hp
    · step as ⟨j1, hj1⟩
      exact ⟨hj1, byte, ho.symm, hp⟩
    · simp only [WP.spec_ok]
      right
      exact ⟨trivial, byte, ho.symm, by simpa using hp⟩

theorem all_token_spec (s : Slice Std.U8) :
    request.all_token s ⦃ r => r = (vals s.val).all isTchar ⦄ := by
  unfold request.all_token request.all_token_loop
  exact all_with_spec _ isTchar token_byte_spec s 0#usize (by simp)

theorem all_graphic_spec (s : Slice Std.U8) :
    request.all_graphic s ⦃ r => r = (vals s.val).all targetByte ⦄ := by
  unfold request.all_graphic request.all_graphic_loop
  refine all_with_spec _ targetByte (fun b => ?_) s 0#usize (by simp)
  simp [core.num.U8.is_ascii_graphic, WP.spec_ok, targetByte]

theorem all_field_value_spec (s : Slice Std.U8) :
    request.all_field_value s ⦃ r => r = (vals s.val).all isFieldByte ⦄ := by
  unfold request.all_field_value request.all_field_value_loop
  exact all_with_spec _ isFieldByte field_value_byte_spec s 0#usize (by simp)

/-- The crate's error for a refusal of the specification. -/
def reqErr : Refusal → request.RequestError
  | .method => .Method
  | .target => .Target
  | .headerName => .HeaderName
  | .headerValue => .HeaderValue
  | .tooManyHeaders => .TooManyHeaders

/-- The field lines a slice of `(name, value)` pairs holds, as octet strings. -/
def absF (headers : Slice (Str × Slice Std.U8)) : List (List Nat × List Nat) :=
  headers.val.map fun p => (vals p.1.val, vals p.2.val)

/-- The crate's answer for an optional refusal. -/
def ofRefusal : Option Refusal → core.result.Result Unit request.RequestError
  | none => .Ok ()
  | some e => .Err (reqErr e)

theorem vals_nil (l : List Std.U8) : (vals l = []) = (l = []) := by simp [vals]

theorem check_field_spec (nm : Str) (value : Slice Std.U8) :
    request.check_field nm value ⦃ r => r = ofRefusal (fieldRefusal (vals nm.val, vals value.val)) ⦄ := by
  unfold request.check_field
  simp only [core.str.Str.is_empty, core.str.Str.as_bytes, bind_ok]
  unfold fieldRefusal
  by_cases h0 : nm.val = []
  · simp [h0, WP.spec_ok, ofRefusal, vals, reqErr]
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false, bind_tc_ok]
    apply WP.spec_bind (m := (ok nm : Result (Slice Std.U8)))
      (Pₘ := fun s : Slice Std.U8 => s = nm) ((WP.spec_ok _).mpr rfl)
    intro s0 hs0
    subst hs0
    have h0' : (vals s0.val = []) = False := by simp [vals_nil, h0]
    apply WP.spec_bind (all_token_spec _)
    intro b hb
    subst hb
    by_cases h1 : (vals s0.val).all isTchar = true
    · simp only [h1, h0', ite_true, decide_false, Bool.not_true, Bool.or_false,
        Bool.false_eq_true, ite_false]
      apply WP.spec_bind (all_field_value_spec value)
      intro b2 hb2
      subst hb2
      by_cases h2 : (vals value.val).all isFieldByte = true
      · simp [h2, WP.spec_ok, ofRefusal]
      · simp [h2, WP.spec_ok, ofRefusal, reqErr]
    · simp [h1, h0', WP.spec_ok, ofRefusal, reqErr]

theorem absF_drop (headers : Slice (Str × Slice Std.U8)) {k : Nat} {p : Str × Slice Std.U8}
    (h : headers.val[k]? = some p) :
    (absF headers).drop k = (vals p.1.val, vals p.2.val) :: (absF headers).drop (k + 1) := by
  unfold absF
  have hk : k < headers.val.length := (List.getElem?_eq_some_iff.mp h).1
  rw [← List.map_drop, ← List.map_drop, List.drop_eq_getElem_cons hk]
  simp [(List.getElem?_eq_some_iff.mp h).2]

theorem check_fields_spec (headers : Slice (Str × Slice Std.U8)) :
    request.check_fields PairShared0StrShared1SliceU8.Insts.Http1RequestFieldLine headers
      ⦃ r => r = ofRefusal ((absF headers).findSome? fieldRefusal) ⦄ := by
  unfold request.check_fields request.check_fields_loop
  apply loop.spec_decr_nat (fun j : Std.Usize => headers.length - j.val)
    (fun j => j.val ≤ headers.length ∧ (absF headers).findSome? fieldRefusal =
      ((absF headers).drop j.val).findSome? fieldRefusal)
  · rintro j ⟨hj, he⟩
    unfold request.check_fields_loop.body
    apply WP.spec_bind (get_at_spec _ _)
    intro o ho
    rcases o with _ | p
    · simp only [WP.spec_ok]
      have := List.getElem?_eq_none_iff.mp ho.symm
      rw [he, List.drop_of_length_le (by simpa [absF] using this)]
      rfl
    · have hlt : j.val < headers.length := (List.getElem?_eq_some_iff.mp ho.symm).1
      obtain ⟨nm, v⟩ := p
      simp only [PairShared0StrShared1SliceU8.Insts.Http1RequestFieldLine,
        PairShared0StrShared1SliceU8.Insts.Http1RequestFieldLine.name,
        PairShared0StrShared1SliceU8.Insts.Http1RequestFieldLine.value, bind_ok]
      apply WP.spec_bind (Pₘ := fun s : Str => s = nm) ((WP.spec_ok nm).mpr rfl)
      intro s hs; rw [hs]
      apply WP.spec_bind (Pₘ := fun s : Slice Std.U8 => s = v) ((WP.spec_ok v).mpr rfl)
      intro s1 hs1; rw [hs1]
      apply WP.spec_bind (check_field_spec nm v)
      intro r hr
      subst hr
      have hd := absF_drop headers ho.symm
      cases hf : fieldRefusal (vals nm.val, vals v.val) with
      | none =>
        simp only [ofRefusal, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [he, hd, hj1]; simp [hf]
      | some e =>
        simp only [ofRefusal, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual_eq,
          WP.spec_ok]
        rw [he, hd]; simp [hf, ofRefusal]
  · exact ⟨by simp, rfl⟩

theorem absF_take (headers : Slice (Str × Slice Std.U8)) {k : Nat} {p : Str × Slice Std.U8}
    (h : headers.val[k]? = some p) :
    (absF headers).take (k + 1) = (absF headers).take k ++ [(vals p.1.val, vals p.2.val)] := by
  unfold absF
  rw [List.take_add_one]
  simp [h]

theorem absF_length (headers : Slice (Str × Slice Std.U8)) :
    (absF headers).length = headers.length := by simp [absF, Slice.length]

theorem lines_take_le (F : List (List Nat × List Nat)) (k : Nat) :
    ((F.take k).map fieldLine).flatten.length ≤ (F.map fieldLine).flatten.length := by
  have := congrArg (fun l => (l.map fieldLine).flatten.length) (List.take_append_drop k F)
  simp only [List.map_append, List.flatten_append, List.length_append] at this
  omega

theorem write_fields_spec (out : alloc.vec.Vec Std.U8) (headers : Slice (Str × Slice Std.U8))
    (hroom : out.length + ((absF headers).map fieldLine).flatten.length ≤ Usize.max) :
    request.write_fields PairShared0StrShared1SliceU8.Insts.Http1RequestFieldLine out headers
      ⦃ o => vals o.val = vals out.val ++ ((absF headers).map fieldLine).flatten ⦄ := by
  unfold request.write_fields request.write_fields_loop
  apply loop.spec_decr_nat
    (fun p : Std.Usize × alloc.vec.Vec Std.U8 => headers.length - p.1.val)
    (fun p => p.1.val ≤ headers.length ∧
      vals p.2.val = vals out.val ++ (((absF headers).take p.1.val).map fieldLine).flatten)
  · rintro ⟨j, o⟩ ⟨hj, he⟩
    simp only at hj he
    unfold request.write_fields_loop.body
    apply WP.spec_bind (get_at_spec _ _)
    intro x hx
    rcases x with _ | p
    · simp only [WP.spec_ok]
      have := List.getElem?_eq_none_iff.mp hx.symm
      rw [he, List.take_of_length_le (by rw [absF_length]; simpa [Slice.length] using this)]
    · have hlt : j.val < headers.length := (List.getElem?_eq_some_iff.mp hx.symm).1
      obtain ⟨nm, v⟩ := p
      have ht := absF_take headers hx.symm
      have hle := lines_take_le (absF headers) (j.val + 1)
      rw [ht] at hle
      simp only [List.map_append, List.flatten_append, List.length_append, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, fieldLine,
        List.length_cons, List.length_nil] at hle
      have hol : o.length = out.length +
          (((absF headers).take j.val).map fieldLine).flatten.length := by
        have := congrArg List.length he
        simp only [vals_length, List.length_append] at this
        exact this
      have hvl : ∀ l : List Std.U8, (vals l).length = l.length := vals_length
      simp only [vals_length] at hle
      simp only [PairShared0StrShared1SliceU8.Insts.Http1RequestFieldLine,
        PairShared0StrShared1SliceU8.Insts.Http1RequestFieldLine.name,
        PairShared0StrShared1SliceU8.Insts.Http1RequestFieldLine.value]
      apply WP.spec_bind (Pₘ := fun s : Str => s = nm) ((WP.spec_ok nm).mpr rfl)
      intro s hs; rw [hs]
      apply WP.spec_bind (m := core.str.Str.as_bytes nm) (Pₘ := fun s : Slice Std.U8 => s = nm)
        ((WP.spec_ok nm).mpr rfl)
      intro s1 hs1; rw [hs1]
      apply WP.spec_bind (extend_spec o nm (by
        simp only [alloc.vec.Vec.length, Slice.length] at hol hroom ⊢; omega))
      intro o1 ho1
      simp only [lift, bind_ok]
      apply WP.spec_bind (extend_spec o1 _ (by
        simp only [alloc.vec.Vec.length, Slice.length, ho1, List.length_append] at hol hroom ⊢
        simp [Array.to_slice, Array.make]; omega))
      intro o2 ho2
      apply WP.spec_bind (Pₘ := fun s : Slice Std.U8 => s = v) ((WP.spec_ok v).mpr rfl)
      intro s3 hs3; rw [hs3]
      apply WP.spec_bind (extend_spec o2 v (by
        simp only [alloc.vec.Vec.length, Slice.length, ho1, ho2, List.length_append] at hol hroom ⊢
        simp [Array.to_slice, Array.make]; omega))
      intro o3 ho3
      apply WP.spec_bind (extend_spec o3 _ (by
        simp only [alloc.vec.Vec.length, Slice.length, ho1, ho2, ho3, List.length_append] at hol hroom ⊢
        simp [Array.to_slice, Array.make]; omega))
      intro o4 ho4
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj1, ht, ho4, ho3, ho2, ho1]
      simp only [vals, List.map_append] at he ⊢
      rw [he]
      simp [fieldLine, Array.to_slice, Array.make, vals]
  · exact ⟨by simp, by simp⟩

theorem headBytes_length (m t : List Nat) (F : List (List Nat × List Nat)) :
    (headBytes m t F).length = m.length + 1 + t.length + 11 + (F.map fieldLine).flatten.length + 2 := by
  simp [headBytes, ascii]; omega

/-- **`write_request_head` writes the specification's head, or refuses as it does.** With room in
`out` for the head, `write_request_head` returns `Ok` and appends exactly
`requestHead method target headers` when the specification writes a head; otherwise it returns
the specification's refusal, the first in the order method, target, count of fields, fields, and
leaves `out` as it was. -/
theorem write_request_head_spec (out : alloc.vec.Vec Std.U8) (method target : Str)
    (headers : Slice (Str × Slice Std.U8))
    (hroom : out.length + (headBytes (vals method.val) (vals target.val) (absF headers)).length ≤
      Usize.max) :
    request.write_request_head out method target headers ⦃ r =>
      match requestHead (vals method.val) (vals target.val) (absF headers) with
      | .ok o => r.1 = .Ok () ∧ vals r.2.val = vals out.val ++ o
      | .error e => r.1 = .Err (reqErr e) ∧ r.2 = out ⦄ := by
  rw [headBytes_length] at hroom
  have hml := vals_length method.val
  have htl := vals_length target.val
  unfold request.write_request_head requestHead
  simp only [core.str.Str.is_empty, core.str.Str.as_bytes, bind_tc_ok, bind_ok]
  by_cases h0 : method.val = []
  · simp [h0, WP.spec_ok, vals, reqErr]
  have h0' : (vals method.val = []) = False := by simp [vals_nil, h0]
  simp only [h0, decide_false, Bool.false_eq_true, ite_false]
  apply WP.spec_bind (m := (ok method : Result (Slice Std.U8)))
    (Pₘ := fun s : Slice Std.U8 => s = method) ((WP.spec_ok _).mpr rfl)
  intro s0 hs0
  rw [hs0]
  apply WP.spec_bind (all_token_spec _)
  intro b hb
  subst hb
  by_cases h1 : (vals method.val).all isTchar = true
  swap
  · simp [h1, h0', WP.spec_ok, reqErr]
  simp only [h1, h0', ite_true, decide_false, Bool.not_true, Bool.or_false, Bool.false_eq_true,
    ite_false]
  by_cases h2 : target.val = []
  · simp [h2, WP.spec_ok, vals, reqErr]
  have h2' : (vals target.val = []) = False := by simp [vals_nil, h2]
  simp only [h2, decide_false, Bool.false_eq_true, ite_false, bind_ok]
  apply WP.spec_bind (m := (ok target : Result (Slice Std.U8)))
    (Pₘ := fun s : Slice Std.U8 => s = target) ((WP.spec_ok _).mpr rfl)
  intro s1 hs1
  rw [hs1]
  apply WP.spec_bind (all_graphic_spec _)
  intro b hb
  subst hb
  by_cases h3 : (vals target.val).all targetByte = true
  swap
  · simp [h3, h2', WP.spec_ok, reqErr]
  simp only [h3, h2', ite_true, decide_false, Bool.not_true, Bool.or_false, Bool.false_eq_true,
    ite_false]
  have hhl := absF_length headers
  by_cases h4 : Slice.len headers > request.REQUEST_HEADERS_MAX
  · have : headersMax < (absF headers).length := by
      rw [hhl]; simp only [request.REQUEST_HEADERS_MAX] at h4; simp [headersMax, Slice.length]
      scalar_tac
    simp [h4, this, WP.spec_ok, reqErr]
  have h4' : ¬ headersMax < (absF headers).length := by
    rw [hhl]; simp only [request.REQUEST_HEADERS_MAX] at h4; simp [headersMax, Slice.length]
    scalar_tac
  simp only [h4, h4', ite_false]
  apply WP.spec_bind (check_fields_spec headers)
  intro r hr
  subst hr
  cases hf : (absF headers).findSome? fieldRefusal with
  | some e =>
    simp only [ofRefusal, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq,
      WP.spec_ok, bind_ok]
    simp [hf]
  | none =>
    simp only [ofRefusal, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok]
    have hvl : ∀ l : List Std.U8, (vals l).length = l.length := vals_length
    apply WP.spec_bind (extend_spec out method (by
      simp only [alloc.vec.Vec.length, Slice.length] at hroom ⊢; omega))
    intro o1 ho1
    apply WP.spec_bind (alloc.vec.Vec.push_spec o1 32#u8 (by
      simp only [alloc.vec.Vec.length, Slice.length, ho1, List.length_append] at hroom ⊢; omega))
    intro o2 ho2
    apply WP.spec_bind (extend_spec o2 target (by
      simp only [alloc.vec.Vec.length, Slice.length, ho1, ho2, List.length_append,
        List.length_singleton] at hroom ⊢; omega))
    intro o3 ho3
    simp only [lift, bind_ok]
    apply WP.spec_bind (extend_spec o3 _ (by
      simp only [alloc.vec.Vec.length, Slice.length, ho1, ho2, ho3, List.length_append,
        List.length_singleton] at hroom ⊢
      simp [Array.to_slice, Array.make, -List.length_flatten]; omega))
    intro o4 ho4
    apply WP.spec_bind (write_fields_spec o4 headers (by
      simp only [alloc.vec.Vec.length, Slice.length, ho1, ho2, ho3, ho4, List.length_append,
        List.length_singleton] at hroom ⊢
      simp [Array.to_slice, Array.make, -List.length_flatten]; omega))
    intro o5 ho5
    have ho5l := congrArg List.length ho5
    simp only [hvl, List.length_append] at ho5l
    refine WP.spec_bind (extend_spec o5 _ ?_) ?_
    · simp only [alloc.vec.Vec.length, Slice.length, ho1, ho2, ho3, ho4, List.length_append,
        List.length_singleton] at ho5l hroom
      simp only [alloc.vec.Vec.length, Slice.length, ho5l]
      simp [Array.to_slice, Array.make, -List.length_flatten] at ho5l ⊢
      omega
    intro o6 ho6
    simp only [WP.spec_ok]
    refine ⟨trivial, ?_⟩
    rw [ho6]
    simp only [vals, List.map_append] at ho5 ⊢
    rw [ho5, ho4, ho3, ho2, ho1]
    simp [headBytes, ascii, Array.to_slice, Array.make, vals]

end req
end http1
