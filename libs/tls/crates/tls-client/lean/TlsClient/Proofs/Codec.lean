import TlsClient.Proofs.Record
import Tls.Spec.Codec

/-!
# The presentation language's reader (RFC 9846 section 3)

`codec::Reader` reads `Tls.Spec.Decoder`'s fields: each theorem relates a call on a reader to the
decoder run on the cursor at the reader's position. A success leaves the reader at the decoder's
final position, and a failure sends the alert of the decoder's error (the note at the end of
section 6).
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.CodecP

open TlsClient.RecordP (errAlert)

/-- The decoder's cursor at the reader's position. -/
def cur (r : codec.Reader) : Tls.Spec.Cursor := ⟨bs r.input.val, r.pos.val⟩

/-- A reader's position lies within its input. -/
def Wf (r : codec.Reader) : Prop := r.pos.val ≤ r.input.length

/-- A reader call agrees with the decoder `d` run from reader `r`. -/
def Reads {α β : Type} (rel : α → β → Prop) (d : Tls.Spec.Decoder β) (r : codec.Reader) :
    core.result.Result α error.Error × codec.Reader → Prop
  | (.Ok a, r') => ∃ b, StateT.run d (cur r) = .ok (b, cur r') ∧ rel a b ∧ r'.input = r.input ∧ Wf r'
  | (.Err e, _) => ∃ de, StateT.run d (cur r) = .error de ∧ errAlert e = some de.alert

theorem bs_slice (l : List Std.U8) (a n : Nat) :
    bs (l.slice a (a + n)) = (bs l).extract a (a + n) := by
  apply ByteArray.ext
  simp [bs, List.slice, List.map_take, List.map_drop]

theorem take_run (c : Tls.Spec.Cursor) (n : Nat) :
    StateT.run (Tls.Spec.Decoder.take n) c =
      if c.pos + n ≤ c.buf.size then .ok (c.buf.extract c.pos (c.pos + n), { c with pos := c.pos + n })
      else .error .truncated := by
  by_cases h : c.pos + n ≤ c.buf.size
  · rw [ite_of_pos h]; simp [Tls.Spec.Decoder.take, h]; rfl
  · rw [ite_of_neg h]; simp [Tls.Spec.Decoder.take, h]; rfl

theorem take_spec (r : codec.Reader) (n : Std.Usize) (hw : Wf r) :
    codec.Reader.take r n ⦃ p =>
      Reads (fun s b => bs s.val = b ∧ s.length = n.val) (Tls.Spec.Decoder.take n.val) r p ⦄ := by
  unfold codec.Reader.take
  unfold Wf at hw
  have hlen : (bs r.input.val).size = r.input.length := by simp [Slice.length]
  step as ⟨rest, hrest⟩
  split
  · rename_i hn
    simp only [error.Error.decode, bind_ok, WP.spec_ok]
    have : ¬ (r.pos.val + n.val ≤ (bs r.input.val).size) := by
      rw [hlen]; scalar_tac
    exact ⟨.truncated, by rw [take_run]; simp only [cur]; simp only [this, ite_false], rfl⟩
  · rename_i hn
    step as ⟨e, he⟩
    step as ⟨out, hout, hol⟩
    have : r.pos.val + n.val ≤ (bs r.input.val).size := by
      rw [hlen]; scalar_tac
    refine ⟨_, ?_, ⟨rfl, by scalar_tac⟩, rfl, ?_⟩
    · rw [take_run]; simp only [cur]; simp only [this, ite_true]
      have he' : e.val = r.pos.val + n.val := by scalar_tac
      rw [hout, he', bs_slice]
    · unfold Wf; simp only [Slice.length] at *; scalar_tac

/-- The number a list of octets spells, most significant first. -/
def beNat (l : List Std.U8) : Nat := l.foldl (fun a x => 256 * a + x.val) 0

theorem bytesToNat_bs (l : List Std.U8) (hl : l.length ≤ 4) :
    Tls.Spec.bytesToNat (bs l) = beNat l := by
  match l, hl with
  | [], _ => rfl
  | [a], _ =>
    rfl
  | [a, b], _ =>
    rfl
  | [a, b, c], _ =>
    rfl
  | [a, b, c, d], _ =>
    rfl

theorem foldl_lt : ∀ (l : List Std.U8) (a k : Nat), a < 256 ^ k →
    l.foldl (fun a x => 256 * a + x.val) a < 256 ^ (k + l.length)
  | [], a, k, h => by simpa using h
  | x :: xs, a, k, h => by
    simp only [List.foldl_cons, List.length_cons]
    have hx : x.val < 256 := by have := x.hBounds; simpa using this
    have := foldl_lt xs (256 * a + x.val) (k + 1) (by rw [Nat.pow_succ]; nlinarith)
    rw [show k + (xs.length + 1) = k + 1 + xs.length by omega]
    exact this

theorem beNat_lt (l : List Std.U8) : beNat l < 256 ^ l.length := by
  simpa [beNat] using foldl_lt l 0 0 (by simp)

theorem beNat_take_succ (l : List Std.U8) (i : Nat) (hi : i < l.length) :
    beNat (l.take (i + 1)) = 256 * beNat (l.take i) + l[i]!.val := by
  rw [List.take_add_one, beNat, List.foldl_append, ← beNat, List.getElem?_eq_getElem hi,
    getElem!_pos l i hi]
  simp

theorem uint_loop_spec (self : codec.Reader) (width : Std.Usize) (b : Slice Std.U8)
    (hb : b.length = width.val) (hw : width.val ≤ 4) :
    codec.Reader.uint_loop self width b 0#u32 0#usize ⦃ x =>
      x.1 = self.input ∧ x.2.1 = self.pos ∧ x.2.2.val = beNat b.val ⦄ := by
  have hbl : b.val.length = width.val := by simpa [Slice.length] using hb
  unfold codec.Reader.uint_loop
  apply loop.spec_decr_nat (fun x : Std.U32 × Std.Usize => width.val - x.2.val)
    (fun x => x.2.val ≤ width.val ∧ x.1.val = beNat (b.val.take x.2.val))
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    simp only at hi hv ⊢
    unfold codec.Reader.uint_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < width.val := by scalar_tac
      have hvb : v.val < 256 ^ 3 := by
        have := beNat_lt (b.val.take i.val)
        rw [← hv] at this
        have hl : (b.val.take i.val).length = i.val := by simp; omega
        rw [hl] at this
        calc v.val < 256 ^ i.val := this
          _ ≤ 256 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      step as ⟨i1, hi1, _⟩
      step with Slice.index_usize_spec b i (by scalar_tac) as ⟨x, hx⟩
      simp only [lift]
      step as ⟨i4, hi4⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [UScalar.val_or, hi1, core.convert.num.FromU32U8.from_val_eq, hi4, beNat_take_succ _ _ (by omega), ← hv,
        getElem!_pos b.val i.val (by omega), ← hx]
      have hxb : x.val < 2 ^ 8 := by have := x.hBounds; simpa using this
      have : v.val <<< 8 % U32.size = v.val <<< 8 := by
        rw [Nat.mod_eq_of_lt]
        · rw [Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]; omega
      rw [this, ← Nat.shiftLeft_add_eq_or_of_lt hxb, Nat.shiftLeft_eq]
      ring
    · rename_i hge
      have : i.val = width.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hv, this, ← hbl, List.take_length]
      simp
  · simp [beNat]

theorem uint_run (c : Tls.Spec.Cursor) (w : Nat) :
    StateT.run (Tls.Spec.Decoder.uint w) c =
      match StateT.run (Tls.Spec.Decoder.take w) c with
      | .ok (b, c') => .ok (Tls.Spec.bytesToNat b, c')
      | .error e => .error e := by
  simp only [Tls.Spec.Decoder.uint, StateT.run_bind]
  cases StateT.run (Tls.Spec.Decoder.take w) c <;> rfl

/-- `Reader::uint`: section 3.3's `width`-octet number. -/
theorem uint_spec (r : codec.Reader) (width : Std.Usize) (hw : Wf r) (h1 : 1 ≤ width.val)
    (h4 : width.val ≤ 4) :
    codec.Reader.uint r width ⦃ p =>
      Reads (fun v n => v.val = n) (Tls.Spec.Decoder.uint width.val) r p ⦄ := by
  unfold codec.Reader.uint
  step as ⟨ri, hri⟩
  step with contains_usize_spec ri width as ⟨b, hb⟩
  step
  · apply WP.spec_bind (take_spec r width hw)
    rintro ⟨r1, self1⟩ h
    cases r1 with
    | Ok val =>
      obtain ⟨bb, hrun, ⟨hbb, hvl⟩, hin, hwf⟩ := h
      step as ⟨cf, hcf⟩
      rw [hcf]
      simp only
      apply WP.spec_bind (uint_loop_spec self1 width val hvl h4)
      rintro ⟨s, i, v⟩ ⟨hs, hi, hv⟩
      simp only at hs hi hv
      show ok (core.result.Result.Ok v, ({ input := s, pos := i } : codec.Reader)) ⦃ _ ⦄
      rw [WP.spec_ok]
      refine ⟨Tls.Spec.bytesToNat bb, ?_, ?_, ?_, ?_⟩
      · rw [uint_run, hrun]
        simp only [cur, hs, hi]
      · show v.val = _
        rw [hv, ← hbb, bytesToNat_bs _ (by simp [Slice.length] at hvl; omega)]
      · simp only [hs, hin]
      · simpa [Wf, hs, hi] using hwf
    | Err e =>
      obtain ⟨de, hrun, he⟩ := h
      step as ⟨cf, hcf⟩
      rw [hcf]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
      exact ⟨de, by rw [uint_run, hrun], he⟩

theorem fromBE_two (x y : BitVec 8) (l : List (BitVec 8)) (hl : l = [x, y]) :
    (BitVec.fromBEBytes l).toNat = 256 * x.toNat + y.toNat := by
  subst hl
  have hx := x.isLt
  have hy := y.isLt
  show (BitVec.fromLEBytes [y, x]).toNat = _
  simp only [BitVec.fromLEBytes]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    List.length_cons, List.length_nil]
  have e16 : 8 * (0 + 1 + 1) = 16 := rfl
  have e8 : 8 * (0 + 1) = 8 := rfl
  simp only [e16, e8, Nat.mul_zero, Nat.zero_mod, Nat.zero_shiftLeft, Nat.or_zero,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (Nat.lt_trans hx (by norm_num : 2 ^ 8 < 2 ^ 16)),
    Nat.mod_eq_of_lt (Nat.lt_trans hy (by norm_num : 2 ^ 8 < 2 ^ 16))]
  have hs : x.toNat <<< 8 % 2 ^ 16 = x.toNat <<< 8 := by
    rw [Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq]; omega
  rw [hs, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]
  ring

theorem from_be2 (a b : Std.U8) (h : [a, b].length = (2#usize).val) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [a, b] h)).val = 256 * a.val + b.val := by
  have : (core.num.U16.from_be_bytes (Array.make 2#usize [a, b] h)).val =
      (BitVec.fromBEBytes ((Array.make 2#usize [a, b] h).val.map U8.bv)).toNat := rfl
  rw [this, fromBE_two a.bv b.bv _ (by simp [Array.make])]
  rfl

/-- `Reader::u8`: section 3.3's `uint8`. -/
theorem u8_spec (r : codec.Reader) (hw : Wf r) :
    codec.Reader.u8 r ⦃ p => Reads (fun v n => v.val = n) Tls.Spec.Decoder.u8 r p ⦄ := by
  unfold codec.Reader.u8
  apply WP.spec_bind (take_spec r 1#usize hw)
  rintro ⟨r1, self1⟩ h
  cases r1 with
  | Ok val =>
    obtain ⟨bb, hrun, ⟨hbb, hvl⟩, hin, hwf⟩ := h
    have hrun' : StateT.run (Tls.Spec.Decoder.take 1) (cur r) = _ := hrun
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only
    have hl : val.val.length = 1 := by simpa [Slice.length] using hvl
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
    step with Slice.index_usize_spec val 0#usize (by scalar_tac) as ⟨y, hy⟩
    refine ⟨Tls.Spec.bytesToNat bb, ?_, ?_, hin, hwf⟩
    · show StateT.run (Tls.Spec.Decoder.uint 1) (cur r) = _
      rw [uint_run, hrun']
    · show y.val = _
      rw [← hbb, bytesToNat_bs _ (by omega), hy]
      simp [hx, beNat]
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    have hrun' : StateT.run (Tls.Spec.Decoder.take 1) (cur r) = _ := hrun
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    exact ⟨de, by show StateT.run (Tls.Spec.Decoder.uint 1) (cur r) = _; rw [uint_run, hrun'], he⟩

/-- `Reader::u16`: section 3.3's `uint16`. -/
theorem u16_spec (r : codec.Reader) (hw : Wf r) :
    codec.Reader.u16 r ⦃ p => Reads (fun v n => v.val = n) Tls.Spec.Decoder.u16 r p ⦄ := by
  unfold codec.Reader.u16
  apply WP.spec_bind (take_spec r 2#usize hw)
  rintro ⟨r1, self1⟩ h
  cases r1 with
  | Ok val =>
    obtain ⟨bb, hrun, ⟨hbb, hvl⟩, hin, hwf⟩ := h
    have hrun' : StateT.run (Tls.Spec.Decoder.take 2) (cur r) = _ := hrun
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only
    have hl : val.val.length = 2 := by simpa [Slice.length] using hvl
    obtain ⟨x, z, hx⟩ := List.length_eq_two.mp hl
    step with Slice.index_usize_spec val 0#usize (by scalar_tac) as ⟨y0, hy0⟩
    step with Slice.index_usize_spec val 1#usize (by scalar_tac) as ⟨y1, hy1⟩
    simp only [lift, bind_ok, WP.spec_ok]
    refine ⟨Tls.Spec.bytesToNat bb, ?_, ?_, hin, hwf⟩
    · show StateT.run (Tls.Spec.Decoder.uint 2) (cur r) = _
      rw [uint_run, hrun']
    · show (core.num.U16.from_be_bytes _).val = _
      rw [from_be2, ← hbb, bytesToNat_bs _ (by omega), hy0, hy1]
      simp [hx, beNat]
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    have hrun' : StateT.run (Tls.Spec.Decoder.take 2) (cur r) = _ := hrun
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    exact ⟨de, by show StateT.run (Tls.Spec.Decoder.uint 2) (cur r) = _; rw [uint_run, hrun'], he⟩

theorem vector_run (c : Tls.Spec.Cursor) (floor ceiling : Nat) :
    StateT.run (Tls.Spec.Decoder.vector floor ceiling) c =
      match StateT.run (Tls.Spec.Decoder.uint (Tls.Spec.lengthWidth ceiling)) c with
      | .ok (len, c1) =>
        if floor ≤ len then
          if len ≤ ceiling then StateT.run (Tls.Spec.Decoder.take len) c1 else .error .aboveCeiling
        else .error .belowFloor
      | .error e => .error e := by
  simp only [Tls.Spec.Decoder.vector, StateT.run_bind]
  rcases StateT.run (Tls.Spec.Decoder.uint (Tls.Spec.lengthWidth ceiling)) c with e | ⟨len, c1⟩
  · rfl
  · dsimp only [Bind.bind, Except.bind]
    by_cases hf : floor ≤ len <;> by_cases hc : len ≤ ceiling <;>
      simp only [hf, hc, Tls.Spec.Decoder.require, ite_true, ite_false] <;> rfl

theorem lengthWidth_bounds (m : Nat) :
    1 ≤ Tls.Spec.lengthWidth m ∧ Tls.Spec.lengthWidth m ≤ 4 := by
  unfold Tls.Spec.lengthWidth; split_ifs <;> omega

/-- `Reader::vector`: section 3.4's `opaque T<min..max>`, when `width` is the length prefix's
width the section sets for `max`. -/
theorem vector_spec (r : codec.Reader) (width min max : Std.Usize) (hw : Wf r)
    (hwidth : width.val = Tls.Spec.lengthWidth max.val) :
    codec.Reader.vector r width min max ⦃ p =>
      Reads (fun s b => bs s.val = b) (Tls.Spec.Decoder.vector min.val max.val) r p ⦄ := by
  have hb := lengthWidth_bounds max.val
  unfold codec.Reader.vector
  apply WP.spec_bind (uint_spec r width hw (by omega) (by omega))
  rintro ⟨r1, self1⟩ h
  cases r1 with
  | Ok val =>
    obtain ⟨n, hrun, hn, hin, hwf⟩ := h
    have hrun' : StateT.run (Tls.Spec.Decoder.uint (Tls.Spec.lengthWidth max.val)) (cur r) =
        .ok (n, cur self1) := by
      rw [← hwidth]; exact hrun
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only
    step as ⟨len, hlen⟩
    split
    · rename_i hlt
      simp only [error.Error.decode, bind_ok, WP.spec_ok]
      refine ⟨.belowFloor, ?_, rfl⟩
      rw [vector_run, hrun']
      have : ¬ (min.val ≤ n) := by scalar_tac
      simp only [this, ite_false]
    · rename_i hge
      split
      · rename_i hgt
        simp only [error.Error.decode, bind_ok, WP.spec_ok]
        refine ⟨.aboveCeiling, ?_, rfl⟩
        rw [vector_run, hrun']
        have h1 : min.val ≤ n := by scalar_tac
        have h2 : ¬ (n ≤ max.val) := by scalar_tac
        simp only [h1, h2, ite_true, ite_false]
      · rename_i hle
        have h1 : min.val ≤ n := by scalar_tac
        have h2 : n ≤ max.val := by scalar_tac
        apply WP.spec_mono (take_spec self1 len hwf)
        rintro ⟨r2, self2⟩ h
        cases r2 with
        | Ok s =>
          obtain ⟨bb, hrun2, ⟨hbb, _⟩, hin2, hwf2⟩ := h
          refine ⟨bb, ?_, hbb, hin2.trans hin, hwf2⟩
          rw [vector_run, hrun']
          simp only [h1, h2, ite_true]
          have : len.val = n := by scalar_tac
          rw [← this]; exact hrun2
        | Err e =>
          obtain ⟨de, hrun2, he⟩ := h
          refine ⟨de, ?_, he⟩
          rw [vector_run, hrun']
          simp only [h1, h2, ite_true]
          have : len.val = n := by scalar_tac
          rw [← this]; exact hrun2
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    have hrun' : StateT.run (Tls.Spec.Decoder.uint (Tls.Spec.lengthWidth max.val)) (cur r) =
        .error de := by
      rw [← hwidth]; exact hrun
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    exact ⟨de, by rw [vector_run, hrun'], he⟩

/-- `Reader::finish`: `Decoder.run`'s last check, which refuses bytes left unread. -/
theorem finish_spec (r : codec.Reader) :
    codec.Reader.finish r ⦃ res =>
      match res with
      | .Ok () => (cur r).pos = (cur r).buf.size
      | .Err e => (cur r).pos ≠ (cur r).buf.size ∧
          errAlert e = some Tls.Spec.DecodeError.trailingBytes.alert ⦄ := by
  unfold codec.Reader.finish codec.Reader.is_empty
  simp only [bind_ok]
  split
  · rename_i h
    simp only [WP.spec_ok, cur, bs_size]
    have := of_decide_eq_true h
    rw [this]; rfl
  · rename_i h
    simp only [WP.spec_ok, cur, bs_size]
    refine ⟨?_, rfl⟩
    intro h'
    apply h
    apply decide_eq_true
    apply UScalar.val_eq_imp
    rw [h']; rfl

/-! ## The writer -/

/-- The octets a writer holds. -/
def wr (w : codec.Writer) : ByteArray := bs (w.out.val.take w.len.val)

/-- A writer's length lies within its buffer. -/
def WWf (w : codec.Writer) : Prop := w.len.val ≤ w.out.length

/-- What a writer call leaves: on success the writer holds `e` after what it held, in the same
buffer; on failure it is unchanged and `e` has no room. -/
def Writes (w : codec.Writer) (e : ByteArray) (x : core.result.Result Unit codec.Overflow × codec.Writer) :
    Prop :=
  match x.1 with
  | .Ok () => wr x.2 = wr w ++ e ∧ WWf x.2 ∧ x.2.out.length = w.out.length
  | .Err _ => x.2 = w ∧ w.out.length - w.len.val < e.size

/-- `Writer::bytes`: appends `b`, or refuses when the buffer has no room for it. -/
theorem bytes_spec (w : codec.Writer) (b : Slice Std.U8) (hw : WWf w) :
    codec.Writer.bytes w b ⦃ x => Writes w (bs b.val) (x.1, x.2.1) ⦄ := by
  unfold codec.Writer.bytes
  unfold WWf at hw
  step as ⟨i2, hi2⟩
  split
  · rename_i hgt
    simp only [WP.spec_ok, Writes, bs_size, true_and]
    simp only [Slice.length] at *; scalar_tac
  · rename_i hle
    step as ⟨i4, hi4⟩
    step as ⟨s, back, hs, hsl, hback⟩
    step as ⟨s1, hs1⟩
    · simp only [Slice.length] at *; scalar_tac
    step as ⟨i6, hi6⟩
    simp only [Writes]
    have hbl : b.val.length = b.length := rfl
    have hroom : w.len.val + b.val.length ≤ w.out.val.length := by
      simp only [Slice.length] at *; scalar_tac
    have hi6' : i6.val = w.len.val + b.val.length := by simp only [Slice.length] at *; scalar_tac
    refine ⟨?_, ?_, ?_⟩
    · simp only [wr, hback, hs1, Slice.setSlice!_val, hi6']
      rw [take_setSlice _ _ _ _ rfl hroom, bs_append]
    · simp only [WWf, Slice.length, hback, hs1, Slice.setSlice!_val, length_setSlice]; omega
    · simp only [Slice.length, hback, hs1, Slice.setSlice!_val, length_setSlice]

theorem bs_eq_of_data (l : List Std.U8) (e : ByteArray) (h : e.data.toList = l.map w8) :
    bs l = e := by
  apply ByteArray.ext; apply Array.ext'; rw [bs_data, h]

/-- `Writer::u8`: section 3.3's `uint8`. -/
theorem w_u8_spec (w : codec.Writer) (v : Std.U8) (hw : WWf w) :
    codec.Writer.u8 w v ⦃ x => Writes w (Tls.Spec.u8 v.val) (x.1, x.2.1) ⦄ := by
  unfold codec.Writer.u8
  have he : bs (Array.to_slice (Array.make 1#usize [v])).val = Tls.Spec.u8 v.val := by
    apply bs_eq_of_data
    rw [Tls.Spec.u8, TlsClient.LabelP.uintBytes_one]
    simp [Array.to_slice, Array.make, w8_ofNat]
  simp only [lift]
  apply WP.spec_bind (by rw [WP.spec_ok] :
    ok (Array.to_slice (Array.make 1#usize [v])) ⦃ s => s = Array.to_slice (Array.make 1#usize [v]) ⦄)
  rintro s rfl
  apply WP.spec_bind (bytes_spec w _ hw)
  rintro ⟨r, self1, back⟩ h
  rw [he] at h
  show ok (r, self1, _) ⦃ _ ⦄
  rw [WP.spec_ok]
  exact h

/-- `Writer::u16`: section 3.3's `uint16`. -/
theorem w_u16_spec (w : codec.Writer) (v : Std.U16) (hw : WWf w) :
    codec.Writer.u16 w v ⦃ x => Writes w (Tls.Spec.u16 v.val) (x.1, x.2.1) ⦄ := by
  unfold codec.Writer.u16
  have he : bs (Array.to_slice (core.num.U16.to_be_bytes v)).val = Tls.Spec.u16 v.val := by
    apply bs_eq_of_data
    rw [← TlsClient.RecordP.u16_bytes]
    simp [Array.to_slice]
  simp only [lift]
  apply WP.spec_bind (by rw [WP.spec_ok] :
    ok (core.num.U16.to_be_bytes v) ⦃ a => a = core.num.U16.to_be_bytes v ⦄)
  rintro a rfl
  apply WP.spec_bind (by rw [WP.spec_ok] :
    ok (Array.to_slice (core.num.U16.to_be_bytes v)) ⦃ s => s = Array.to_slice (core.num.U16.to_be_bytes v) ⦄)
  rintro s rfl
  apply WP.spec_bind (bytes_spec w _ hw)
  rintro ⟨r, self1, back⟩ h
  rw [he] at h
  show ok (r, self1, _) ⦃ _ ⦄
  rw [WP.spec_ok]
  exact h

theorem u32_be (x : Std.U32) :
    x.bv.toBEBytes = [BitVec.ofNat 8 (x.val / 2 ^ 24), BitVec.ofNat 8 (x.val / 2 ^ 16),
      BitVec.ofNat 8 (x.val / 2 ^ 8), BitVec.ofNat 8 x.val] := by
  rw [BitVec.toBEBytes, BitVec.toLEBytes, ite_eq_left (by omega), BitVec.toLEBytes,
    ite_eq_left (by omega), BitVec.toLEBytes, ite_eq_left (by omega), BitVec.toLEBytes,
    ite_eq_left (by omega), BitVec.toLEBytes, ite_eq_right (by omega)]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;> omega

theorem uintBytes_four (x : Nat) : (Tls.Spec.uintBytes 4 x).data.toList =
    [UInt8.ofNat (x / 256 ^ 3), UInt8.ofNat (x / 256 ^ 2), UInt8.ofNat (x / 256),
      UInt8.ofNat x] := by
  simp [Tls.Spec.uintBytes, Array.range_succ]

theorem u32_bytes (x : Std.U32) :
    (core.num.U32.to_be_bytes x).val.map w8 = (Tls.Spec.uintBytes 4 x.val).data.toList := by
  rw [uintBytes_four]
  simp only [core.num.U32.to_be_bytes, Array.from_val, u32_be, List.map_cons, List.map_nil,
    TlsClient.RecordP.w8_bv]
  simp only [BitVec.toNat_ofNat, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;> omega

theorem uintBytes_drop (x w : Nat) (h1 : 1 ≤ w) (h4 : w ≤ 4) :
    (Tls.Spec.uintBytes 4 x).data.toList.drop (4 - w) = (Tls.Spec.uintBytes w x).data.toList := by
  rw [uintBytes_four]
  obtain h | h | h | h : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := (by omega)
  all_goals (subst h; simp [Tls.Spec.uintBytes, Array.range_succ])

theorem w_uint_tail (w : codec.Writer) (width : Std.Usize) (val : Std.U32) (hw : WWf w)
    (h1 : 1 ≤ width.val) (h4 : width.val ≤ 4) :
    (do
      let be ← lift (core.num.U32.to_be_bytes val)
      let i2 ← 4#usize - width
      let s ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) be { start := i2 }
      let (r2, self1, bytes_back) ← codec.Writer.bytes w s
      ok (r2, self1, fun self2 => { w with out := (bytes_back self2).out })) ⦃ x =>
      Writes w (Tls.Spec.uintBytes width.val val.val) (x.1, x.2.1) ⦄ := by
  simp only [lift]
  apply WP.spec_bind (by rw [WP.spec_ok] :
    ok (core.num.U32.to_be_bytes val) ⦃ a => a = core.num.U32.to_be_bytes val ⦄)
  rintro be rfl
  step as ⟨i2, hi2⟩
  step as ⟨s, hs, _⟩
  apply WP.spec_bind (bytes_spec w s hw)
  rintro ⟨r, self1, back⟩ h
  have he : bs s.val = Tls.Spec.uintBytes width.val val.val := by
    apply bs_eq_of_data
    rw [hs, ← uintBytes_drop _ _ h1 h4, ← u32_bytes]
    simp [Array.to_slice, List.map_drop, hi2]
  rw [he] at h
  show ok (r, self1, _) ⦃ _ ⦄
  rw [WP.spec_ok]
  exact h

theorem pow_le_u32 (w : Nat) (h4 : w ≤ 4) : 256 ^ w ≤ U32.max + 1 := by
  have : 256 ^ w ≤ 256 ^ 4 := Nat.pow_le_pow_right (by norm_num) h4
  simp [U32.max, U32.numBits] at *; omega

/-- `Writer::uint`: section 3.3's `width`-octet number, refused when it does not fit in
`width` octets (`Encoder.uint`) or in the buffer. -/
theorem w_uint_spec (w : codec.Writer) (width v : Std.Usize) (hw : WWf w) (h1 : 1 ≤ width.val)
    (h4 : width.val ≤ 4) :
    codec.Writer.uint w width v ⦃ x =>
      match Tls.Spec.Encoder.uint width.val v.val with
      | .ok e => Writes w e (x.1, x.2.1)
      | .error _ => x.1 = .Err () ∧ x.2.1 = w ⦄ := by
  unfold codec.Writer.uint
  step as ⟨ri, hri⟩
  step with contains_usize_spec ri width as ⟨b, hb⟩
  step
  have hp := pow_le_u32 width.val h4
  split
  · rename_i hlt
    step as ⟨i, hi⟩
    have hwl : width.val < 4 := by scalar_tac
    step as ⟨i1, hi1⟩
    case hy =>
      have := System.Platform.numBits_eq
      rcases this with h | h <;> rw [h] <;> omega
    split
    · rename_i hne
      have hbig : ¬ v.val < 256 ^ width.val := by
        intro hv
        have : v.val >>> i.val = 0 := by
          rw [Nat.shiftRight_eq_div_pow, hi, Nat.div_eq_of_lt]
          rw [show 2 ^ (8 * width.val) = 256 ^ width.val by rw [Nat.pow_mul]]; exact hv
        have h0 : i1 = 0#usize := UScalar.val_eq_imp _ _ (by rw [hi1, this]; rfl)
        simp [h0] at hne
      simp only [Tls.Spec.Encoder.uint, hbig, ite_false, WP.spec_ok]
      trivial
    · rename_i heq
      have hsmall : v.val < 256 ^ width.val := by
        have h0 : i1.val = 0 := by simpa using heq
        rw [hi1, Nat.shiftRight_eq_div_pow, hi] at h0
        rw [show 256 ^ width.val = 2 ^ (8 * width.val) by rw [Nat.pow_mul]]
        exact (Nat.div_eq_zero_iff_lt (by positivity)).mp h0
      step as ⟨r, hr1, hr2⟩
      obtain ⟨val, hval, hvv⟩ := hr1 (by omega)
      subst hval
      simp only [core.result.Result.map_err_ok]
      step as ⟨cf, hcf⟩
      rw [hcf]
      simp only [Tls.Spec.Encoder.uint, hsmall, ite_true]
      have := w_uint_tail w width val hw h1 h4
      rw [hvv] at this
      exact this
  · rename_i hge
    have hw4 : width.val = 4 := by scalar_tac
    step as ⟨r, hr1, hr2⟩
    by_cases hv : v.val ≤ U32.max
    · obtain ⟨val, hval, hvv⟩ := hr1 hv
      subst hval
      have hsmall : v.val < 256 ^ width.val := by
        rw [hw4]; simp [U32.max, U32.numBits] at hv; omega
      simp only [core.result.Result.map_err_ok]
      step as ⟨cf, hcf⟩
      rw [hcf]
      simp only [Tls.Spec.Encoder.uint, hsmall, ite_true]
      have := w_uint_tail w width val hw h1 h4
      rw [hvv] at this
      exact this
    · have hval := hr2 (by omega)
      subst hval
      have hbig : ¬ v.val < 256 ^ width.val := by
        rw [hw4]; simp [U32.max, U32.numBits] at hv; omega
      simp only [core.result.Result.map_err_err,
        codec.Writer.uint.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorOverflow,
        codec.Writer.uint.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorOverflow.call_once,
        bind_tc_ok, bind_ok]
      step as ⟨cf, hcf⟩
      rw [hcf]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok, Tls.Spec.Encoder.uint, hbig,
        ite_false]
      trivial

theorem lt_lengthWidth (c : Nat) (h : c < 2 ^ 32) : c < 256 ^ Tls.Spec.lengthWidth c := by
  unfold Tls.Spec.lengthWidth; split_ifs <;> simp_all

/-- `Writer::vector`: section 3.4's `opaque x<floor..ceiling>` (`Encoder.vector`), for contents
the caller has checked against the bounds. On a refusal the buffer had no room for it. -/
theorem w_vector_spec (w : codec.Writer) (width : Std.Usize) (b : Slice Std.U8) (floor ceiling : Nat)
    (hw : WWf w) (hwidth : width.val = Tls.Spec.lengthWidth ceiling) (hc : ceiling < 2 ^ 32)
    (hf : floor ≤ b.length) (hcl : b.length ≤ ceiling) :
    codec.Writer.vector w width b ⦃ x =>
      ∃ e, Tls.Spec.Encoder.vector floor ceiling (bs b.val) = .ok e ∧
      match x.1 with
      | .Ok () => wr x.2.1 = wr w ++ e ∧ WWf x.2.1 ∧ x.2.1.out.length = w.out.length
      | .Err _ => w.out.length - w.len.val < e.size ⦄ := by
  have hb := lengthWidth_bounds ceiling
  have hlt : b.length < 256 ^ width.val := by
    rw [hwidth]; exact Nat.lt_of_le_of_lt hcl (lt_lengthWidth ceiling hc)
  have henc : Tls.Spec.Encoder.vector floor ceiling (bs b.val) =
      .ok (Tls.Spec.uintBytes width.val b.length ++ bs b.val) := by
    have h1 : ¬ b.val.length < floor := by simp [Slice.length] at *; omega
    have h2 : ¬ ceiling < b.val.length := by simp [Slice.length] at *; omega
    simp only [Tls.Spec.Encoder.vector, hwidth, bs_size]
    rw [ite_of_neg h1, ite_of_neg h2]
    rfl
  unfold codec.Writer.vector
  have huint := w_uint_spec w width (Slice.len b) hw (by omega) (by omega)
  have hlen : (Slice.len b).val = b.length := rfl
  have hok : Tls.Spec.Encoder.uint width.val (Slice.len b).val =
      .ok (Tls.Spec.uintBytes width.val b.length) := by
    simp only [Tls.Spec.Encoder.uint, hlen, hlt, ite_true]; rfl
  apply WP.spec_bind huint
  rintro ⟨r, self1, back⟩ h
  rw [hok] at h
  simp only [Writes] at h
  cases r with
  | Ok u =>
    obtain ⟨hwr, hwf, hol⟩ := h
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only
    apply WP.spec_bind (bytes_spec self1 b hwf)
    rintro ⟨r2, self2, back2⟩ h2
    show ok (r2, self2, _) ⦃ _ ⦄
    rw [WP.spec_ok]
    refine ⟨_, henc, ?_⟩
    simp only [Writes] at h2
    cases r2 with
    | Ok u2 =>
      obtain ⟨hwr2, hwf2, hol2⟩ := h2
      exact ⟨by rw [hwr2, hwr, ByteArray.append_assoc], hwf2, hol2.trans hol⟩
    | Err e2 =>
      obtain ⟨_, hroom⟩ := h2
      simp only [ByteArray.size_append, bs_size] at *
      have := congrArg ByteArray.size hwr
      simp only [wr, bs_size, ByteArray.size_append, List.length_take] at this hroom ⊢
      unfold WWf at hw hwf
      simp only [Slice.length] at *
      omega
  | Err e =>
    obtain ⟨_, hroom⟩ := h
    step as ⟨cf, hcf⟩
    rw [hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    refine ⟨_, henc, ?_⟩
    simp only [ByteArray.size_append, bs_size] at *
    omega

end TlsClient.CodecP