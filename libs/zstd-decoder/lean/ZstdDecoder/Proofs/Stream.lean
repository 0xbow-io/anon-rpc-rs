/-
`Huffman::decode` on one literal stream, against RFC 8878 sections 4.2.2 and 3.1.1.3.1.1:
for a stream that `Bits::new` accepts, the symbols written and the verdict are the RFC's.
-/
module
public import ZstdDecoder.Proofs.Fast
public import ZstdDecoder.Proofs.Read
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

/-- `Huffman::decode`: picks `S` symbols per load so that `S` codes fit 56 bits. -/
theorem huffman_decode_frame (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (b : Bits) (hb : InFrame b) (ha : b.start.val ≤ b.at.val)
    (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) :
    Huffman.decode self b out ⦃ r =>
      match frameFrom full B (spec.le (nats b.frame.val)) b.start.val out.length b.at.val with
      | none => r.1 = .Err (Error.Invalid PAST_START)
      | some (L', q) => if q = b.start.val then r.1 = .Ok () ∧ written r.2.val = L'.map some
        else r.1 = .Err (Error.Invalid BITS_LEFT) ⦄ := by
  have hlong : self.longest.val = B := ht.1
  have hB := ht.2.1.2.1
  unfold Huffman.decode
  split
  · rename_i h
    have : self.longest.val ≤ 8 := by scalar_tac
    exact decode_by_spec self full B ht 7#usize (by decide) (by simp; omega) b hb ha out
  · rename_i h
    have : 8 < self.longest.val := by scalar_tac
    split
    · rename_i h9
      exact decode_by_spec self full B ht 6#usize (by decide) (by simp; omega) b hb ha out
    · rename_i h9
      exact decode_by_spec self full B ht 5#usize (by decide) (by simp; omega) b hb ha out

theorem streamTop_lt (l : List Std.U8) (t : Nat) (h : spec.streamTop (nats l) = some t) :
    t < 8 * l.length := by
  simp only [spec.streamTop, nats, List.getLast?_map, List.length_map] at h
  cases hl : l.getLast? with
  | none => rw [hl] at h; cases h
  | some x =>
    rw [hl] at h
    simp only [Option.map_some] at h
    split at h
    · cases h
    · rename_i hx
      simp only [Option.some.injEq] at h
      have hlog : Nat.log2 x.val < 8 := (Nat.log2_lt hx).2 (by have := x.hBounds; simpa using this)
      have hpos : 0 < l.length := by
        cases l with
        | nil => simp at hl
        | cons _ _ => simp
      omega

/-- One literal stream: for a `Bits` that `Bits::new frame start end` returned, `decode` writes
the RFC's symbols and returns `Ok` exactly when the RFC decodes the stream, and otherwise
returns the RFC's refusal. -/
theorem stream_decode_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (frame : Slice Std.U8) (start e : Std.Usize) (h1 : start.val ≤ e.val) (h2 : e.val ≤ frame.length)
    (h8 : 8 ≤ start.val) (hm : 8 * frame.length + 8 ≤ Usize.max) (t : Nat)
    (htop : spec.streamTop (nats ((frame.val.drop start.val).take (e.val - start.val))) = some t)
    (b : Bits) (hbf : b.frame = frame) (hbs : b.start.val = 8 * start.val)
    (hba : b.at.val = 8 * start.val + t) (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) :
    Huffman.decode self b out ⦃ r =>
      match spec.decodeStream full B (nats ((frame.val.drop start.val).take (e.val - start.val)))
        out.length with
      | .ok l => r.1 = .Ok () ∧ written r.2.val = l.map some
      | .pastStart => r.1 = .Err (Error.Invalid PAST_START)
      | .bitsLeft => r.1 = .Err (Error.Invalid BITS_LEFT)
      | .noMark => False ⦄ := by
  have hc := ht.2.1
  have hB := hc.2.1
  set bytes := (frame.val.drop start.val).take (e.val - start.val)
  have hfl : frame.length = frame.val.length := rfl
  have hbl : bytes.length = e.val - start.val := by simp [bytes]; omega
  have hlt := streamTop_lt bytes t htop
  have hb : InFrame b := ⟨by omega, by rw [hbf]; omega, by rw [hbf]; exact hm⟩
  apply WP.spec_mono (huffman_decode_frame self full B ht b hb (by omega) out)
  intro r hr
  have hX : spec.le (nats bytes) = spec.le (nats b.frame.val) / 2 ^ (8 * start.val) % 2 ^ (8 * (e.val - start.val)) := by
    rw [hbf, le_take, le_drop, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul]
  have hfe := frame_eq full B (spec.le (nats b.frame.val)) (8 * start.val) (8 * (e.val - start.val)) (nats bytes)
    hc (by omega) hX out.length t (by omega)
  rw [hbs, hba, hfe] at hr
  unfold spec.decodeStream
  rw [htop]
  dsimp only
  revert hr
  cases hd : decodeFrom full B (nats bytes) out.length t with
  | none => intro hr; exact hr
  | some p =>
    obtain ⟨l, q⟩ := p
    intro hr
    simp only [Option.map_some] at hr
    cases q with
    | zero => simpa using hr
    | succ q =>
      rw [if_neg (by omega)] at hr
      exact hr

/-- A table `of` accepted is a `Table` of the RFC's tree. -/
theorem table_of_agrees (ws : List Nat) (self : Huffman) (r : core.result.Result Unit Error) (h : Huffman)
    (full : List Nat) (B : Nat) (ha : OfAgrees ws self r h) (hw : spec.weights ws = .tree full B) :
    Table h full B := by
  have hf := tree_facts ws full B hw
  simp only [OfAgrees, hw] at ha
  exact ⟨ha.2.2.2.1, hf, ha.2.2.2.2.1⟩

/-- `Huffman::read` then `decode`, end to end on the RFC's example tree (section 4.2.1.3) and the
one-byte stream `0b0110_1001`: `Ok`, writing the symbols 0, 1, 2. -/
theorem stream_example (self : Huffman) (bytes : Bytes) (frame0 : Slice Std.U8)
    (hb : bytes.val = [132#u8, 0x43#u8, 0x20#u8, 0x10#u8])
    (frame : Slice Std.U8) (hf : nats frame.val = [0, 0, 0, 0, 0, 0, 0, 0, 0b0110_1001])
    (b : Bits) (hbf : b.frame = frame) (hbs : b.start.val = 64) (hba : b.at.val = 70)
    (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) (hout : out.length = 3) :
    (do let r ← Huffman.read self bytes frame0; Huffman.decode r.2.2 b out) ⦃ r =>
      r.1 = .Ok () ∧ written r.2.val = [some 0, some 1, some 2] ⦄ := by
  apply WP.spec_bind (read_direct self bytes frame0 132#u8 _ hb (by decide))
  intro r hr
  have hw : directWeights ((132#u8 : Std.U8).val - 127)
      (([0x43#u8, 0x20#u8, 0x10#u8].take (((132#u8 : Std.U8).val - 127 + 1) / 2)).map (·.val)) =
      [4, 3, 2, 0, 1] := by decide
  rw [if_neg (by decide), hw] at hr
  obtain ⟨-, hagree, -⟩ := hr
  have ht := table_of_agrees _ _ _ _ _ _ hagree example_weights
  have hl : frame.length = 9 := by
    have := congrArg List.length hf; simp [nats] at this; exact this
  have hm : 8 * frame.length + 8 ≤ Usize.max := by
    have := usize_size_max; simp only [UScalar.size_def] at this; omega
  have hbytes : nats ((frame.val.drop (8#usize : Std.Usize).val).take
      ((9#usize : Std.Usize).val - (8#usize : Std.Usize).val)) = [0b0110_1001] := by
    simp only [nats, List.map_take, List.map_drop] at hf ⊢; rw [hf]; rfl
  have htop : spec.streamTop (nats ((frame.val.drop (8#usize : Std.Usize).val).take
      ((9#usize : Std.Usize).val - (8#usize : Std.Usize).val))) = some 6 := by rw [hbytes]; decide
  apply WP.spec_mono (stream_decode_spec r.2.2 _ _ ht frame 8#usize 9#usize (by decide) (by rw [hl]; decide)
    (by decide) hm 6 htop b hbf (by rw [hbs]; rfl) (by rw [hba]; rfl) out)
  intro r' hr'
  have hd : spec.decodeStream [4, 3, 2, 0, 1, 1] 4 [0b0110_1001] 3 = .ok [0, 1, 2] := by decide
  rw [hbytes, hout, hd] at hr'
  simpa using hr'

end zstd_decoder
