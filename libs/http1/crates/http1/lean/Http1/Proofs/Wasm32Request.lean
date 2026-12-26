/-
`write_chunk` on a 32-bit target, against `Http1/Spec/Request.lean`.

`Http1.Wasm32.Funs` extracts `request::write_chunk` for wasm32, where `HEX_PLACES` is 8 and the
chunk-size line 10 octets. With `System.Platform.numBits = 32` it appends exactly `chunk data`
(`wasm32.write_chunk_spec`), which the decoder reads back to `data`
(`wasm32.write_chunk_reads_back`); a body of such chunks and the last chunk decodes to its
pieces (`wasm32.written_body_decodes`). `write_chunk_appends_chunk` puts the two targets
together.
-/
import Http1.Proofs.Request
import Http1.Wasm32.Funs
open Aeneas Aeneas.Std Result

namespace http1.wasm32
open Http1.Chunked Http1.Request http1.frame http1.req

theorem hex_digits_get_w : ∀ i : Nat, i < 16 →
    (request.HEX_DIGITS.val[i]?).map (·.val) = some (hexChar i) := by
  unfold request.HEX_DIGITS
  decide

/-- The chunk-size line as the loop leaves it: CRs before `start`, the low `8 - start` hex
digits of the length, and two CRs. -/
def LineAtW (L : Nat) (line : Array Std.U8 10#usize) (start : Nat) : Prop :=
  vals line.val = List.replicate start 13 ++ (pad (8 - start) L).map hexChar ++ [13, 13]

theorem write_chunk_loop_spec_w (L : Nat) (hL : 0 < L) (hL2 : L < 2 ^ 32)
    (line : Array Std.U8 10#usize) (start rest : Std.Usize) (h1 : start.val ≤ 8)
    (h2 : LineAtW L line start.val) (h3 : rest.val = L / 16 ^ (8 - start.val))
    (h4 : start.val < 8 → 16 ^ (7 - start.val) ≤ L) :
    request.write_chunk_loop line start rest ⦃ r =>
      r.2.val < 8 ∧ 8 - r.2.val = (hexVals L).length ∧
      vals r.1.val = List.replicate r.2.val 13 ++ (hexVals L).map hexChar ++ [13, 13] ⦄ := by
  unfold request.write_chunk_loop
  apply loop.spec_decr_nat (fun p : Array Std.U8 10#usize × Std.Usize × Std.Usize => p.2.1.val)
    (fun p => p.2.1.val ≤ 8 ∧ LineAtW L p.1 p.2.1.val ∧ p.2.2.val = L / 16 ^ (8 - p.2.1.val) ∧
      (p.2.1.val < 8 → 16 ^ (7 - p.2.1.val) ≤ L))
  · rintro ⟨ln, st, rs⟩ ⟨g1, g2, g3, g4⟩
    simp only at g1 g2 g3 g4
    unfold request.write_chunk_loop.body
    simp only
    by_cases hr : rs > 0#usize
    · rw [if_pos hr]
      by_cases hs : st > 0#usize
      · rw [if_pos hs]
        step as ⟨st1, hst1⟩
        have hlen : ln.val.length = 10 := by simp
        have hst18 : st1.val < 10 := by scalar_tac
        obtain ⟨x, hx⟩ : ∃ x, (Array.to_slice ln).val[st1.val]? = some x :=
          get_some (by simp [Array.to_slice]; omega)
        have hrs : (rs &&& 15#usize).val = rs.val % 16 := by
          simp only [UScalar.val_and]
          have : (15#usize).val = 2 ^ 4 - 1 := rfl
          rw [this, Nat.and_two_pow_sub_one_eq_mod]
        have hr16 : rs.val % 16 < 16 := Nat.mod_lt _ (by omega)
        obtain ⟨d, hd, hdv⟩ : ∃ d, request.HEX_DIGITS.val[rs.val % 16]? = some d ∧
            d.val = hexChar (rs.val % 16) := by
          have := hex_digits_get_w _ hr16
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
          · unfold LineAtW at g2 ⊢
            rw [hback, hgb, Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, hsl])]
            rw [Slice.set_opt_val_eq, set_opt_some, hsl, vals_set, g2, hst1, hdv]
            rw [List.append_assoc, set_front _ _ _ (by omega)]
            have e1 : 8 - (st.val - 1) = (8 - st.val) + 1 := by omega
            rw [e1, pad_front, ← g3]
            simp
          · rw [hrs1, Nat.shiftRight_eq_div_pow, g3]
            have e1 : 8 - st1.val = (8 - st.val) + 1 := by omega
            rw [e1, Nat.pow_succ, Nat.div_div_eq_div_mul]
            rfl
          · intro _
            have e1 : 7 - st1.val = 8 - st.val := by omega
            rw [e1]
            have : 0 < rs.val := by scalar_tac
            rw [g3] at this
            exact (Nat.div_pos_iff.mp this).2
      · rw [if_neg hs]
        have hs0 : st.val = 0 := by scalar_tac
        exfalso
        have : 0 < rs.val := by scalar_tac
        rw [g3, hs0, Nat.div_pos_iff] at this
        have : L < 16 ^ (8 - 0) := by simpa using hL2
        omega
    · rw [if_neg hr]
      have hr0 : rs.val = 0 := by scalar_tac
      rw [g3, Nat.div_eq_zero_iff] at hr0
      simp only [WP.spec_ok]
      have hlt : L < 16 ^ (8 - st.val) := by
        rcases hr0 with h | h
        · simp at h
        · exact h
      have hst : st.val < 8 := by
        by_contra hc
        have : st.val = 8 := by omega
        rw [this] at hlt; simp at hlt; omega
      have hp := pad_hexVals (8 - st.val) L (by omega) (by
        have := g4 hst; have e : 8 - st.val - 1 = 7 - st.val := by omega
        rw [e]; exact this) hlt
      refine ⟨hst, ?_, ?_⟩
      · rw [← hp, pad_length]
      · unfold LineAtW at g2; rw [g2, hp]
  · exact ⟨h1, h2, h3, h4⟩

theorem hex_places_spec_w (hw : System.Platform.numBits = 32) :
    request.HEX_PLACES ⦃ x => x.val = 8 ⦄ := by
  unfold request.HEX_PLACES
  step*

/-- **`write_chunk` writes the chunk of its data.** On a target whose `usize` has 32 bits (wasm32, armv7, i686), for the
wasm32 extraction with its 10-octet line, with
room in `out`, `write_chunk` appends to `out` exactly `chunk data`: nothing for no data, else
the length in uppercase hex without leading zeros, CRLF, the data and CRLF. -/
theorem write_chunk_spec (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8)
    (hw : System.Platform.numBits = 32)
    (hroom : out.length + (chunk (vals data.val)).length ≤ Usize.max) :
    request.write_chunk out data ⦃ o => vals o.val = vals out.val ++ chunk (vals data.val) ⦄ := by
  unfold request.write_chunk
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases h0 : data.length = 0
  · have : data.val = [] := List.eq_nil_of_length_eq_zero h0
    simp [h0, this, WP.spec_ok, chunk, vals]
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    have hmax : Usize.max = 2 ^ 32 - 1 := by simp [Usize.max, Usize.numBits, hw]
    have hdl : data.length ≤ Usize.max := Slice.length_ineq data
    set L := data.length with hLdef
    have hL : 0 < L := by omega
    have hL2 : L < 2 ^ 32 := by omega
    apply WP.spec_bind (hex_places_spec_w hw)
    intro start hstart
    have hrep : LineAtW L (Array.repeat 10#usize 13#u8) start.val := by
      unfold LineAtW; rw [hstart]; simp [vals, pad]
    apply WP.spec_bind (write_chunk_loop_spec_w L hL hL2 _ start (Slice.len data) (by omega) hrep
      (by rw [Slice.len_val, hstart]; simp; rfl) (by omega))
    rintro ⟨line1, start1⟩ ⟨g1, g2, g3⟩
    simp only at g1 g2 g3
    step as ⟨digits, hdig⟩
    have hk := hexVals_length L 8 (by simpa using hL2) (by omega)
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
    have hlen1 : line1.val.length = 10 := by simp
    obtain ⟨x, hx⟩ : ∃ x, sl.val[i1.val]? = some x := get_some (by rw [hsl]; omega)
    rw [ho, hx]
    simp only
    have tv : ∀ {n : Std.Usize} (v : Array Std.U8 n), (Array.to_slice v).val = v.val :=
      fun v => by simp [Array.to_slice]
    have hne : vals data.val ≠ [] := by
      intro h; apply h0; rw [hLdef, Slice.length, ← req.vals_length, h]; rfl
    have hvl : (vals data.val).length = L := by rw [req.vals_length]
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
      have e : 8 + 1 - start1.val = H.length + 1 := by omega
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
      rw [Slice.length, ← req.vals_length, htv]; simp
    have hdL : data.val.length = L := rfl
    have htL : t.val.length = H.length + 2 := htl
    have hvd : (vals data.val).length = data.val.length := req.vals_length _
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

/-- **The chunk `write_chunk` writes reads back to its data.** On a 32-bit target, with room in
`out`, `write_chunk` appends octets that the decoder's automaton, between chunks, reads to
exactly `data`, stopping between chunks again before whatever follows. -/
theorem write_chunk_reads_back (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8)
    (hw : System.Platform.numBits = 32)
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
      rw [req.vals_length]; omega
    exact feed_chunk _ rest e f hn hl he

/-- **A body written on a 32-bit target decodes to its data.** For octets `w` that are `out0`
followed by the chunks of `pieces`, as `wasm32.write_chunk_spec` gives them one call at a time,
and then the last chunk, a new decoder's `decode` returns `Ok`, appends exactly the pieces' data
in order, takes exactly the body's octets and ends at the body's end. Each piece is a slice, so
on this target under `2 ^ 32` octets. -/
theorem written_body_decodes (pieces : List (List Nat)) (rest : List Nat) (w : List Nat)
    (hw : System.Platform.numBits = 32)
    (out0 : List Nat) (hwr : w = out0 ++ (pieces.map chunk).flatten)
    (hp : ∀ p ∈ pieces, p.length ≤ Usize.max)
    (input : Slice Std.U8) (hin : vals input.val = (writeLastChunk w).drop out0.length ++ rest)
    (out : alloc.vec.Vec Std.U8) (hc : out.length + input.length ≤ Usize.max) :
    (do let d ← chunked.ChunkedDecoder.new; d.decode input out) ⦃ r =>
      ∃ n, r.1 = .Ok n ∧ n.val = (chunkedBody pieces).length ∧ (abs r.2.1).phase = .done ∧
        ∃ o, r.2.2.val = out.val ++ o ∧ vals o = pieces.flatten ⦄ := by
  have hm : Usize.max < 2 ^ 64 := by simp [Usize.max, Usize.numBits, hw]
  exact req.written_body_decodes pieces rest w out0 hwr
    (fun p hp' => by have := hp p hp'; omega) input hin out hc

end http1.wasm32

namespace http1

/-- **On both targets, `write_chunk` appends `chunk data`.** With room in `out`: on a 64-bit
target the host extraction, and on a 32-bit target the wasm32 extraction, each append exactly
the chunk of the data. -/
theorem write_chunk_appends_chunk (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8)
    (hroom : out.length + (Http1.Request.chunk (vals data.val)).length ≤ Usize.max) :
    (System.Platform.numBits = 64 → request.write_chunk out data
      ⦃ o => vals o.val = vals out.val ++ Http1.Request.chunk (vals data.val) ⦄) ∧
    (System.Platform.numBits = 32 → wasm32.request.write_chunk out data
      ⦃ o => vals o.val = vals out.val ++ Http1.Request.chunk (vals data.val) ⦄) :=
  ⟨fun hw => req.write_chunk_spec out data hw hroom,
    fun hw => wasm32.write_chunk_spec out data hw hroom⟩

end http1
