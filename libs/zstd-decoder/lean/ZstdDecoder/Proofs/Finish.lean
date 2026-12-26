module
public import ZstdDecoder.Proofs.Symbol
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

theorem or_one_div (x k : Nat) (hk : 0 < k) : (x ||| 1) / 2 ^ k = x / 2 ^ k := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib]
  have : (1 : Nat) >>> k = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
  rw [this, Nat.or_zero]

theorem or_one_mod (x : Nat) : (x ||| 1) % 2 = 1 := by
  rw [Nat.or_mod_two_eq_one]; right; rfl

theorem trailingZeros_of (k : Nat) : ∀ R : Nat, R % 2 ^ (k + 1) = 2 ^ k → trailingZeros R = k := by
  induction k with
  | zero =>
    intro R h
    have h0 : R ≠ 0 := by intro h0; subst h0; simp at h
    rw [trailingZeros, dif_neg h0, if_pos (by simpa using h)]
  | succ k ih =>
    intro R h
    have h0 : R ≠ 0 := by intro h0; subst h0; simp at h
    have h2 : R % 2 = 0 := by
      have := Nat.mod_mod_of_dvd R (Nat.pow_dvd_pow 2 (show 1 ≤ k + 1 + 1 by omega))
      rw [h, Nat.pow_one] at this
      rw [← this, Nat.pow_succ, Nat.mul_mod_left]
    rw [trailingZeros, dif_neg h0, if_neg (by omega), ih (R / 2)]
    rw [← Nat.mod_mul_right_div_self, show 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) by rw [Nat.pow_succ 2 (k+1)]; ring, h,
      Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]

/-- `trailing_zeros` finds a marker bit `k` with nothing below it. -/
theorem tz_spec (R : Std.U64) (k : Nat) (hk : k < 64) (h : R.val % 2 ^ (k + 1) = 2 ^ k) :
    core.num.U64.trailing_zeros R ⦃ t => t.val = k ⦄ := by
  have h0 : R.val ≠ 0 := by intro h0; rw [h0] at h; simp at h
  simp only [core.num.U64.trailing_zeros, WP.spec_ok, if_neg h0, trailingZeros_of k R.val h]
  show (BitVec.ofNat 32 k).toNat = k
  simp only [BitVec.toNat_ofNat]; omega

/-- A marker bit `c` with nothing below it moves up with the register. -/
theorem marker_shift (R c n : Nat) (h : R % 2 ^ (c + 1) = 2 ^ c) (hcn : c + n < 64) :
    R * 2 ^ n % 2 ^ 64 % 2 ^ (c + n + 1) = 2 ^ (c + n) := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
    show c + n + 1 = (c + 1) + n by omega, Nat.pow_add 2 (c + 1) n, Nat.mul_mod_mul_right, h, ← Nat.pow_add]

/-- The register's top `m` bits are the frame's `m` bits below bit `q`. -/
def Reg (F q m R : Nat) : Prop := m ≤ 64 ∧ m ≤ q ∧ R / 2 ^ (64 - m) = F / 2 ^ (q - m) % 2 ^ m

theorem reg_window (F q m R B : Nat) (h : Reg F q m R) (hB : B ≤ m) :
    R / 2 ^ (64 - B) = F / 2 ^ (q - B) % 2 ^ B := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [show 64 - B = (64 - m) + (m - B) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, h3,
    frame_top F q m B hB h2]

theorem reg_shift (F q m R n : Nat) (h : Reg F q m R) (hn : n ≤ m) :
    Reg F (q - n) (m - n) (R * 2 ^ n % 2 ^ 64) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  rw [top_bits R n (m - n) (by omega), show 64 - n - (m - n) = 64 - m by omega, h3, show q - n - (m - n) = q - m by omega,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem word_total (frame : Slice Std.U8) (first : Std.Usize) : word frame first ⦃ _ => True ⦄ := by
  unfold word
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split
  · simp only [bind_ok, core.slice.Slice.first_chunk]
    split <;> simp
  · simp

theorem peek_at_total (frame : Slice Std.U8) (p : Std.Usize) : peek_at frame p ⦃ _ => True ⦄ := by
  unfold peek_at
  simp only [lift, bind_ok]
  step
  step with word_total
  simp only [core.num.Usize.wrapping_neg, bind_ok]
  step
  have : i4.val < 8 := by rw [i4_post]; omega
  step*

/-- `marked` sets the register's lowest bit, whatever the position. -/
theorem marked_any (b : Bits) : Bits.marked b ⦃ R => R.val % 2 = 1 ⦄ := by
  unfold Bits.marked Bits.peek
  step with peek_at_total
  simp only [bind_ok, WP.spec_ok, UScalar.val_or]
  exact or_one_mod _

/-- `marked` on a reader inside its frame: the register's top 57 bits are the frame's 57 bits
below the position, and its lowest bit is set. -/
theorem marked_spec (b : Bits) (h : Reads b) :
    Bits.marked b ⦃ R => R.val % 2 = 1 ∧ Reg (spec.le (nats b.frame.val)) b.at.val 57 R.val ⦄ := by
  unfold Bits.marked
  step with bits_peek_spec b h
  simp only [WP.spec_ok, UScalar.val_or]
  refine ⟨or_one_mod _, by omega, by have := h.1; omega, ?_⟩
  obtain ⟨hs, hb⟩ := p_post
  rw [p_post1, Nat.add_zero] at hs hb
  have h1 := h.1
  have hal : align b.at.val ≤ 7 := by simp only [align]; omega
  rw [show (1#u64 : Std.U64).val = 1 from rfl, show (64 - 57 : Nat) = 7 from rfl,
    or_one_div _ 7 (by norm_num), hb, show (7 : Nat) = 64 - 57 from rfl,
    top_bits _ _ 57 (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  omega

/-- One more symbol after `i`. -/
theorem frameFrom_snoc (full : List Nat) (B F lo : Nat) (i : Nat) : ∀ q,
    frameFrom full B F lo (i + 1) q = (frameFrom full B F lo i q).bind fun r =>
      (frameFrom full B F lo 1 r.2).map fun r' => (r.1 ++ r'.1, r'.2) := by
  induction i with
  | zero =>
    intro q
    simp only [frameFrom, Option.bind_some]
    split
    · split
      · rfl
      · rfl
    · rfl
  | succ i ih =>
    intro q
    rw [frameFrom]
    conv => rhs; rw [frameFrom]
    split
    · split
      · rw [ih]
        cases frameFrom full B F lo i _ with
        | none => rfl
        | some r =>
          simp only [Option.bind_some, Option.map_some, Option.map_map]
          cases frameFrom full B F lo 1 r.2 <;> rfl
      · rfl
    · rfl

/-- The state of a run of symbols read from one register: `i` symbols `l` taken from a
position `a`, `c` bits shifted out, the register's marker bit at `k0 + c` with nothing below it.
While the position is at or above the stream's start `lo`, the register's top `m0 - c` bits are
the frame's bits below `a - c`, and the symbols are the frame decoding's, or that decoding ran
past `lo`. -/
def Run (full : List Nat) (B F lo a k0 m0 i c R : Nat) (l : List Nat) : Prop :=
  l.length = i ∧ c ≤ B * i ∧ R % 2 ^ (k0 + c + 1) = 2 ^ (k0 + c) ∧
    (lo ≤ a → Reg F (a - c) (m0 - c) R ∧
      (frameFrom full B F lo i a = some (l, a - c) ∨ (frameFrom full B F lo i a = none ∧ a < lo + c)))

theorem run_zero (full : List Nat) (B F lo a k0 m0 R : Nat) (h1 : R % 2 ^ (k0 + 1) = 2 ^ k0)
    (hA : lo ≤ a → Reg F a m0 R) : Run full B F lo a k0 m0 0 0 R [] :=
  ⟨rfl, by omega, by simpa using h1, fun h => ⟨by simpa using hA h, Or.inl (by simp [frameFrom])⟩⟩

theorem run_step (full : List Nat) (B F lo a k0 m0 i c R s n : Nat) (l : List Nat)
    (hrun : Run full B F lo a k0 m0 i c R l) (hi : (i + 1) * B ≤ m0) (hk : k0 + m0 ≤ 63)
    (hd : decodeWindow full B (R / 2 ^ (64 - B)) = some (s, n)) (hn : n ≤ B) :
    Run full B F lo a k0 m0 (i + 1) (c + n) (R * 2 ^ n % 2 ^ 64) (l ++ [s]) := by
  obtain ⟨hl, hc, hm, hA⟩ := hrun
  have hBi : B * (i + 1) = B * i + B := by ring
  have hcB : c + B ≤ m0 := by rw [Nat.mul_comm] at hi; omega
  refine ⟨by simp [hl], by omega, ?_, fun hlo => ?_⟩
  · rw [show k0 + (c + n) = k0 + c + n by omega]
    exact marker_shift R (k0 + c) n hm (by omega)
  obtain ⟨hreg, hcase⟩ := hA hlo
  have hw := reg_window F (a - c) (m0 - c) R B hreg (by omega)
  have hrs := reg_shift F (a - c) (m0 - c) R n hreg (by omega)
  rw [show a - c - n = a - (c + n) by omega, show m0 - c - n = m0 - (c + n) by omega] at hrs
  refine ⟨hrs, ?_⟩
  rw [frameFrom_snoc]
  rcases hcase with h | ⟨h, hlt⟩
  · rw [h]
    simp only [Option.bind_some, frameFrom]
    rw [← hw, hd]
    by_cases hfit : lo + n ≤ a - c
    · left
      simp only [if_pos hfit, Option.map_some]
      congr 2
      omega
    · right
      simp only [if_neg hfit]
      exact ⟨rfl, by omega⟩
  · right
    rw [h]
    exact ⟨rfl, by omega⟩

/-- The bytes a slice of `MaybeUninit<u8>` holds: `none` where none is written. -/
abbrev written (l : List (core.mem.maybe_uninit.MaybeUninit Std.U8)) : List (Option Nat) :=
  l.map (·.map UScalar.val)

theorem written_set (l : List Nat) (rest : List (core.mem.maybe_uninit.MaybeUninit Std.U8)) (i : Nat)
    (x : Std.U8) (cur : List (core.mem.maybe_uninit.MaybeUninit Std.U8)) (hl : l.length = i)
    (hi : i < rest.length) (hcur : written cur = l.map some ++ written (rest.drop i)) :
    written (cur.set i (some x)) = (l ++ [x.val]).map some ++ written (rest.drop (i + 1)) := by
  rw [written, List.map_set, ← written, hcur, List.set_append_right _ _ (by simp [hl])]
  simp only [List.length_map, hl, Nat.sub_self]
  simp only [written, List.map_drop]
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  simp

/-- `finish`'s loop over the fewer than five bytes after its chunks. -/
theorem finish_rest_spec (self : Huffman) (full : List Nat) (B F lo a : Nat) (ht : Table self full B)
    (rest : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) (hr : rest.length < 5)
    (R0 : Std.U64) (hrun : Run full B F lo a 0 57 0 0 R0.val []) :
    Huffman.finish_loop1 self rest R0 0#usize ⦃ r => ∃ c l, Run full B F lo a 0 57 rest.length c r.2.val l ∧
      written r.1.val = l.map some ⦄ := by
  have hB := ht.2.1.2.1
  unfold Huffman.finish_loop1
  refine loop_run _ (fun x : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8) × Std.U64 × Std.Usize =>
      rest.length - x.2.2.val)
    (fun x => x.1.length = rest.length ∧ x.2.2.val ≤ rest.length ∧ ∃ c l,
      Run full B F lo a 0 57 x.2.2.val c x.2.1.val l ∧ written x.1.val = l.map some ++ written (rest.val.drop x.2.2.val))
    (fun _ (r : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8) × Std.U64) =>
      ∃ c l, Run full B F lo a 0 57 rest.length c r.2.val l ∧ written r.1.val = l.map some)
    ?_ (rest, R0, 0#usize) ⟨rfl, by simp, 0, [], hrun, by simp⟩
  rintro ⟨cur, R, i⟩ ⟨hlen, hi, c, l, hrn, hw⟩
  dsimp only at hlen hi hrn hw ⊢
  unfold Huffman.finish_loop1.body
  simp only [Slice.len, lift, bind_ok]
  split
  · rename_i hlt
    have hlt' : i.val < rest.length := by simp only [Slice.length] at hlen ⊢; scalar_tac
    step with symbol_spec self full B ht R
    simp only [core.mem.maybe_uninit.MaybeUninit.new, bind_ok]
    step*
    simp only [Steps]
    refine ⟨⟨by rw [s_post]; simp [Slice.set, hlen], by omega, c + n, l ++ [i2.val], ?_, ?_⟩,
      by omega, fun _ h => h⟩
    · rw [i3_post, i2_post1]
      exact run_step full B F lo a 0 57 i.val c R.val _ n l hrn (by nlinarith) (by norm_num) i2_post n_post1
    · rw [s_post, Slice.set_val_eq, i3_post]
      exact written_set l rest.val i.val i2 cur.val hrn.1 hlt' hw
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have hi' : i.val = rest.length := by simp only [Slice.length] at hlen ⊢; scalar_tac
    refine ⟨c, l, hi' ▸ hrn, ?_⟩
    rw [hw, hi']
    simp [Slice.length]

/-- `finish`'s loop over the five bytes of chunk `k`. -/
theorem finish_chunk_spec (self : Huffman) (full : List Nat) (B F lo a0 : Nat) (ht : Table self full B)
    (chunks : Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) 5#usize)) (k : Std.Usize)
    (hk : k.val < chunks.length) (R0 : Std.U64) (hrun : Run full B F lo a0 0 57 0 0 R0.val []) :
    Huffman.finish_loop0_loop0 self chunks k R0 0#usize ⦃ r => ∃ c l A,
      Run full B F lo a0 0 57 5 c r.2.val l ∧ r.1.val = chunks.val.set k.val A ∧
      written A.val = l.map some ⦄ := by
  have hB := ht.2.1.2.1
  unfold Huffman.finish_loop0_loop0
  let T := Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) 5#usize)
  refine loop_run _ (fun x : T × Std.U64 × Std.Usize => 5 - x.2.2.val)
    (fun x => x.2.2.val ≤ 5 ∧ ∃ c l A, Run full B F lo a0 0 57 x.2.2.val c x.2.1.val l ∧
      x.1.val = chunks.val.set k.val A ∧
      written A.val = l.map some ++ written ((chunks.val[k.val]).val.drop x.2.2.val))
    (fun _ (r : T × Std.U64) => ∃ c l A, Run full B F lo a0 0 57 5 c r.2.val l ∧
      r.1.val = chunks.val.set k.val A ∧ written A.val = l.map some)
    ?_ (chunks, R0, 0#usize) ⟨by simp, 0, [], chunks.val[k.val], hrun, by simp, by simp⟩
  rintro ⟨cur, R, i⟩ ⟨hi, c, l, A, hrn, hcur, hw⟩
  dsimp only at hi hrn hcur hw ⊢
  unfold Huffman.finish_loop0_loop0.body
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    have hlt' : i.val < 5 := by scalar_tac
    step with symbol_spec self full B ht R
    simp only [core.mem.maybe_uninit.MaybeUninit.new, bind_ok]
    have hkc : k.val < cur.length := by
      simp only [Slice.length] at hk ⊢; rw [hcur]; simpa using hk
    step
    have hak : a = A := by
      rw [a_post]; simp only [hcur]; simp [List.getElem_set_self]
    step
    step*
    simp only [Steps]
    refine ⟨⟨by omega, c + n, l ++ [i1.val], a1, ?_, ?_, ?_⟩, by omega, fun _ h => h⟩
    · rw [i2_post, i1_post1]
      exact run_step full B F lo a0 0 57 i.val c R.val _ n l hrn (by nlinarith) (by norm_num) i1_post n_post1
    · rw [index_mut_back_post, Slice.set_val_eq, hcur, List.set_set]
    · rw [a1_post, Array.set_val_eq, i2_post, hak]
      exact written_set l (chunks.val[k.val]).val i.val i1 A.val hrn.1 (by simp; omega) hw
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have hi' : i.val = 5 := by scalar_tac
    refine ⟨c, l, A, hi' ▸ hrn, hcur, ?_⟩
    rw [hw, hi']
    simp

theorem frameFrom_add (full : List Nat) (B F lo : Nat) (i j : Nat) : ∀ q,
    frameFrom full B F lo (i + j) q = (frameFrom full B F lo i q).bind fun r =>
      (frameFrom full B F lo j r.2).map fun r' => (r.1 ++ r'.1, r'.2) := by
  induction i with
  | zero => intro q; simp only [Nat.zero_add, frameFrom, Option.bind_some, List.nil_append]; cases frameFrom full B F lo j q <;> rfl
  | succ i ih =>
    intro q
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [frameFrom]
    split
    · split
      · rw [ih]
        cases frameFrom full B F lo i _ with
        | none => rfl
        | some r =>
          simp only [Option.bind_some, Option.map_some]
          cases frameFrom full B F lo j r.2 <;> rfl
      · rfl
    · rfl

theorem frameFrom_below (full : List Nat) (B F lo j q : Nat) (hc : Complete full B) (hq : q < lo) :
    frameFrom full B F lo (j + 1) q = none := by
  simp only [frameFrom]
  split
  · rw [if_neg (by omega)]
  · rfl

/-- Where a decoding from `a0` stands after `t` symbols: at `q` with symbols `L`, or past the
stream's start and below it. -/
def Pos (full : List Nat) (B F lo a0 t q : Nat) (L : List Nat) : Prop :=
  L.length = t ∧ q ≤ a0 ∧
    (frameFrom full B F lo t a0 = some (L, q) ∨ (frameFrom full B F lo t a0 = none ∧ q < lo))

theorem pos_zero (full : List Nat) (B F lo a0 : Nat) : Pos full B F lo a0 0 a0 [] :=
  ⟨rfl, le_refl _, Or.inl rfl⟩

/-- A run of `j` symbols from the position moves it on. -/
theorem pos_run (full : List Nat) (B F lo a0 t q k0 m0 j c R : Nat) (L l : List Nat)
    (hc : Complete full B) (hlo0 : 0 < lo) (hP : Pos full B F lo a0 t q L) (hrun : Run full B F lo q k0 m0 j c R l) :
    Pos full B F lo a0 (t + j) (q - c) (L ++ l) := by
  obtain ⟨hL, hq, hcase⟩ := hP
  obtain ⟨hl, hcj, -, hA⟩ := hrun
  refine ⟨by simp [hL, hl], by omega, ?_⟩
  rw [frameFrom_add]
  rcases hcase with h | ⟨h, hlt⟩
  · rw [h, Option.bind_some]
    by_cases hlo : lo ≤ q
    · rcases (hA hlo).2 with h2 | ⟨h2, hlt2⟩
      · left; rw [h2]; rfl
      · right; rw [h2]; exact ⟨rfl, by omega⟩
    · cases j with
      | zero =>
        have : c = 0 := by simpa using hcj
        subst this
        have : l = [] := List.eq_nil_of_length_eq_zero hl
        subst this
        left; simp [frameFrom]
      | succ j =>
        right; rw [frameFrom_below full B F lo j q hc (by omega)]; exact ⟨rfl, by omega⟩
  · right; rw [h]; exact ⟨rfl, by omega⟩

/-- A reader of a frame that fits in memory with room to spare, whose stream starts at or above
frame bit 64 and whose position is inside the frame. -/
def InFrame (b : Bits) : Prop :=
  64 ≤ b.start.val ∧ b.at.val ≤ 8 * b.frame.length ∧ 8 * b.frame.length + 7 ≤ Usize.max

/-- `marked` starts a run at the reader's position. -/
theorem marked_run (full : List Nat) (B : Nat) (b : Bits) (h : InFrame b) :
    Bits.marked b ⦃ R => Run full B (spec.le (nats b.frame.val)) b.start.val b.at.val 0 57 0 0 R.val [] ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hlo : b.start.val ≤ b.at.val
  · apply WP.spec_mono (marked_spec b ⟨by omega, h2, h3⟩)
    rintro R ⟨hR, hreg⟩
    exact run_zero _ _ _ _ _ _ _ _ (by simpa using hR) (fun _ => hreg)
  · apply WP.spec_mono (marked_any b)
    intro R hR
    exact run_zero _ _ _ _ _ _ _ _ (by simpa using hR) (fun h => absurd h hlo)

theorem skip_val (b : Bits) (n : Std.U32) :
    Bits.skip b n ⦃ b' => b'.frame = b.frame ∧ b'.start = b.start ∧ b'.at.val = b.at.val - n.val ⦄ := by
  unfold Bits.skip
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨trivial, trivial, ?_⟩
  rw [sat_sub_val, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := n.hBounds; have := usize_bits_ge32; simp [UScalar.size_def] at *; omega)]

theorem written_append (A B : List (core.mem.maybe_uninit.MaybeUninit Std.U8)) :
    written (A ++ B) = written A ++ written B := List.map_append

theorem set_zero_drop {α : Type _} (l : List α) (k : Nat) (a : α) (h : k < l.length) :
    (l.drop k).set 0 a = a :: l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons h]; rfl

/-- `finish`'s loop over its whole chunks of five. -/
theorem finish_chunks_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (b : Bits) (hb : InFrame b)
    (chunks : Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) 5#usize)) :
    Huffman.finish_loop0 self b.frame b.start b.at chunks 0#usize ⦃ r => r.1 = b.frame ∧
      r.2.1 = b.start ∧ ∃ L As, Pos full B (spec.le (nats b.frame.val)) b.start.val b.at.val
        (5 * chunks.length) r.2.2.1.val L ∧ r.2.2.2.val = As ∧
        written (As.flatMap (·.val)) = L.map some ⦄ := by
  have hc := ht.2.1
  have hB := hc.2.1
  set F := spec.le (nats b.frame.val)
  set lo := b.start.val
  set a0 := b.at.val
  obtain ⟨h64, hat, hm⟩ := hb
  unfold Huffman.finish_loop0
  let C := Slice (Std.Array (core.mem.maybe_uninit.MaybeUninit Std.U8) 5#usize)
  refine loop_run _ (fun x : Slice Std.U8 × Std.Usize × Std.Usize × C × Std.Usize => chunks.length - x.2.2.2.2.val)
    (fun x => x.1 = b.frame ∧ x.2.1 = b.start ∧ x.2.2.2.2.val ≤ chunks.length ∧
      ∃ L As, Pos full B F lo a0 (5 * x.2.2.2.2.val) x.2.2.1.val L ∧
        x.2.2.2.1.val = As ++ chunks.val.drop x.2.2.2.2.val ∧ As.length = x.2.2.2.2.val ∧
        written (As.flatMap (·.val)) = L.map some)
    (fun _ (r : Slice Std.U8 × Std.Usize × Std.Usize × C) => r.1 = b.frame ∧
      r.2.1 = b.start ∧ ∃ L As, Pos full B F lo a0 (5 * chunks.length) r.2.2.1.val L ∧ r.2.2.2.val = As ∧
        written (As.flatMap (·.val)) = L.map some)
    ?_ (b.frame, b.start, b.at, chunks, 0#usize)
    ⟨rfl, rfl, by simp, [], [], pos_zero _ _ _ _ _, by simp, rfl, by simp⟩
  rintro ⟨fr, st, q, cur, k⟩ ⟨hfr, hst, hk, L, As, hP, hcur, hAs, hw⟩
  dsimp only at hfr hst hk hP hcur hAs hw ⊢
  subst hfr hst
  unfold Huffman.finish_loop0.body
  simp only [Slice.len]
  split
  · rename_i hlt
    have hcl0 : chunks.length = chunks.val.length := rfl
    have hcl : cur.val.length = chunks.val.length := by
      rw [hcur, List.length_append, List.length_drop, hAs]; omega
    have hlt' : k.val < chunks.length := by simp only [Slice.length] at hlt ⊢; scalar_tac
    have hq : q.val ≤ a0 := hP.2.1
    step with marked_run full B { frame := b.frame, start := b.start, «at» := q } ⟨h64, show q.val ≤ 8 * b.frame.length by omega, hm⟩
    step with finish_chunk_spec self full B F lo q.val ht cur k (by simp only [Slice.length]; omega) marked marked_post
    have hrun := chunks1_post
    have hcur1 := chunks1_post1
    have hA := chunks1_post2
    have hc55 : c ≤ 55 := by have := hrun.2.1; nlinarith
    step with tz_spec _ c (by omega) (by simpa using hrun.2.2.1)
    step with skip_val
    step*
    simp only [Steps]
    refine ⟨⟨bits_post, bits_post1, by omega, L ++ l, As ++ [A], ?_, ?_, by simp [hAs, k1_post], ?_⟩,
      by omega, fun _ h => h⟩
    · rw [bits_post2, c_post, k1_post, show 5 * (k.val + 1) = 5 * k.val + 5 by ring]
      exact pos_run full B F lo a0 _ _ 0 57 5 c _ L l hc (by omega) hP hrun
    · rw [k1_post, hcur1, hcur, List.set_append_right _ _ (by omega), hAs, Nat.sub_self]
      rw [set_zero_drop _ _ _ (by omega)]
      simp
    · rw [List.flatMap_append, written_append, hw]
      simp [hA]
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have hk' : k.val = chunks.length := by simp only [Slice.length] at hge ⊢; scalar_tac
    refine ⟨trivial, trivial, L, As, hk' ▸ hP, ?_, hw⟩
    rw [hcur, hk']
    simp [Slice.length]

theorem frameFrom_ge (full : List Nat) (B F lo : Nat) (t : Nat) : ∀ q0 L q, lo ≤ q0 →
    frameFrom full B F lo t q0 = some (L, q) → lo ≤ q := by
  induction t with
  | zero => intro q0 L q h e; simp only [frameFrom, Option.some.injEq, Prod.mk.injEq] at e; omega
  | succ t ih =>
    intro q0 L q h e
    simp only [frameFrom] at e
    split at e
    · split at e
      · rename_i s n _ hfit
        cases hr : frameFrom full B F lo t (q0 - n) with
        | none => rw [hr] at e; cases e
        | some r =>
          rw [hr] at e
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
          exact e.2 ▸ ih (q0 - n) r.1 r.2 (by omega) (by rw [hr])
      · cases e
    · cases e

theorem pos_trans (full : List Nat) (B F lo a0 t q t2 q2 : Nat) (L L2 : List Nat) (_hlo0 : 0 < lo)
    (h1 : Pos full B F lo a0 t q L) (h2 : Pos full B F lo q t2 q2 L2) :
    Pos full B F lo a0 (t + t2) q2 (L ++ L2) := by
  obtain ⟨hL, hq, hc1⟩ := h1
  obtain ⟨hL2, hq2, hc2⟩ := h2
  refine ⟨by simp [hL, hL2], by omega, ?_⟩
  rw [frameFrom_add]
  rcases hc1 with e | ⟨e, hlt⟩
  · rw [e, Option.bind_some]
    rcases hc2 with e2 | ⟨e2, hlt2⟩
    · left; rw [e2]; rfl
    · right; rw [e2]; exact ⟨rfl, hlt2⟩
  · right; rw [e]; exact ⟨rfl, by omega⟩

/-- `Huffman::finish`: decodes the rest of a stream's symbols, five to a register, and checks the
stream ends exactly at its start. From a position the decoding from `a0` reached after `t`
symbols `L`, the `out.len()` symbols more are the frame decoding's, and the verdict is its. -/
theorem finish_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (b : Bits) (hb : InFrame b) (a0 t : Nat) (L : List Nat) (ha0 : b.start.val ≤ a0)
    (hP : Pos full B (spec.le (nats b.frame.val)) b.start.val a0 t b.at.val L)
    (out : Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)) :
    Huffman.finish self b out ⦃ r =>
      match frameFrom full B (spec.le (nats b.frame.val)) b.start.val (t + out.length) a0 with
      | none => r.1 = .Err (Error.Invalid PAST_START)
      | some (L', q) => if q = b.start.val then r.1 = .Ok () ∧ L.map some ++ written r.2.val = L'.map some
        else r.1 = .Err (Error.Invalid BITS_LEFT) ⦄ := by
  have hc := ht.2.1
  set F := spec.le (nats b.frame.val)
  set lo := b.start.val
  have h64 := hb.1
  unfold Huffman.finish
  simp only [core.slice.Slice.as_chunks_mut, core.slice.Slice.as_chunks,
    dif_pos (show 0 < (5#usize : Std.Usize).val by decide), bind_ok]
  apply WP.spec_bind (finish_chunks_spec self full B ht b hb _)
  rintro ⟨fr, st, q, ch⟩ ⟨hfr, hst, L1, As, hP1, hch, hw1⟩
  dsimp only at hfr hst hP1 hch hw1 ⊢
  subst hfr hst
  have hq : q.val ≤ b.at.val := hP1.2.1
  have hat := hb.2.1
  step with marked_run full B { frame := b.frame, start := b.start, «at» := q } ⟨h64, show q.val ≤ 8 * b.frame.length by omega, hb.2.2⟩
  have hrl : (Slice.from (List.drop (out.val.length / (5#usize : Std.Usize).val * (5#usize : Std.Usize).val) out.val)
      (by have := out.property; simp; omega)).length < 5 := by
    simp [Slice.length]; omega
  apply WP.spec_bind (finish_rest_spec self full B F lo q.val ht _ hrl r r_post)
  rintro ⟨rest1, R1⟩ ⟨c, l2, hrun2, hw2⟩
  dsimp only at hrun2 hw2 ⊢
  have hc44 : c ≤ 44 := by
    have h1 := hrun2.2.1
    have h2 := Nat.mul_le_mul hc.2.1 (show _ ≤ 4 from Nat.le_of_lt_succ hrl)
    omega
  step with tz_spec _ c (by omega) (by simpa using hrun2.2.2.1)
  step with skip_val
  -- Where the whole decoding stands.
  have hlen5 : (Slice.from (chunksOf 5#usize (by decide) out.val) (by
      rw [chunksOf_length]; have := out.property; exact le_trans (Nat.div_le_self _ _) this)).length =
      out.val.length / 5 := by simp [Slice.length, chunksOf_length]
  rw [hlen5] at hP1
  have hP2 := pos_run full B F lo b.at.val _ q.val 0 57 _ c R1.val L1 l2 hc (by omega) hP1 hrun2
  have hP3 := pos_trans full B F lo a0 t b.at.val _ _ L _ (by omega) hP hP2
  have htot : t + (5 * (out.val.length / 5) + (Slice.from (List.drop (out.val.length / (5#usize : Std.Usize).val *
      (5#usize : Std.Usize).val) out.val) (by have := out.property; simp; omega)).length) = t + out.length := by
    simp [Slice.length]; omega
  rw [htot] at hP3
  obtain ⟨-, -, hcase⟩ := hP3
  simp only [Bits.left, bind_ok]
  have hcs := Usize.checked_sub_bv_spec bits1.at bits1.start
  have hflat : (List.flatMap (fun x => x.val) ch.val ++ rest1.val).length ≤ Usize.max := by
    have e1 := congrArg List.length hw1
    have e2 := congrArg List.length hw2
    simp only [written, List.length_map] at e1 e2
    rw [List.length_append, ← hch] at *
    rw [e1, e2, hP1.1, hrun2.1]
    have := out.property
    simp [Slice.length] at htot ⊢
    omega
  simp only [dif_pos hflat]
  have hwr : L.map some ++ written (List.flatMap (fun x => x.val) ch.val ++ rest1.val) =
      (L ++ (L1 ++ l2)).map some := by
    rw [written_append, hch, hw1, hw2]; simp
  rw [bits1_post1] at hcs ⊢
  have hat1 : bits1.at.val = q.val - c := by rw [bits1_post2, c_post]
  rcases hcase with e | ⟨e, hlt⟩
  · rw [e]
    have hge := frameFrom_ge full B F lo _ a0 _ _ ha0 e
    revert hcs
    cases Usize.checked_sub bits1.at b.start with
    | none => intro hcs; simp only at hcs; omega
    | some z =>
      intro hcs
      obtain ⟨-, hz, -⟩ := hcs
      simp only
      split
      · rename_i h0
        simp only [WP.spec_ok, if_pos (show q.val - c = lo by omega)]
        exact ⟨trivial, by simpa using hwr⟩
      · rename_i hn0
        simp only [WP.spec_ok, if_neg (show ¬ q.val - c = lo by intro h; apply hn0; omega)]
  · rw [e]
    revert hcs
    cases Usize.checked_sub bits1.at b.start with
    | none => intro; simp only [WP.spec_ok]
    | some z => intro hcs; obtain ⟨h1, -, -⟩ := hcs; omega

end zstd_decoder
