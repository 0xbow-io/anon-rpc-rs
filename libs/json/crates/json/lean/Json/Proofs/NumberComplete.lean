/-
Completeness of the number reader, RFC 8259 section 6: `text_number` reads every number whose
value the decoder takes (a `u64`, an `i64`, or a finite float in range) to its end, and answers
that value (`text_number_complete`).
-/
module
public import Json.Proofs.ValueAccept
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace json.read
open rfc8259 scan

set_option allowUnsafeReducibility true in
attribute [local reducible] Aeneas.Std.Str

theorem num_exp_loop (p : Parser) (fits : Fits p.src) : ∀ (ds : Text) (a : Std.Usize) (x : Std.I32)
    (v : Nat) {w : Text}, x.val = v → rest p.src a = ds ++ w → Digits ds → Stopped isDigit w →
    ∃ b y over, Parser.exponent_loop p.src a p.remaining_depth p.content p.skip_key p.strict
      p.store p.ignored x = ok (b, y, over) ∧
      if (valueFrom v ds : ℤ) ≤ I32.max then over = false ∧ y.val = valueFrom v ds ∧ Span p.src a ds b
      else over = true ∧ ∃ d1 d2, ds = d1 ++ d2 ∧ Span p.src a d1 b := by
  intro ds
  induction ds with
  | nil =>
    intro a x v w hx h _ stop
    refine ⟨a, x, false, ?_, ?_⟩
    · unfold Parser.exponent_loop
      rw [loop_unfold]
      unfold Parser.exponent_loop.body
      rw [List.nil_append] at h
      simp only [byte_eq, h, bind_ok]
      cases w with
      | nil => simp
      | cons b w =>
        have hb := stop b (by simp); rw [digit_iff] at hb
        by_cases h1 : 48#u8 ≤ b
        · have h2 : ¬ b ≤ 57#u8 := fun h2 => hb ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
    · rw [valueFrom_nil, ite_eq_left (by rw [← hx]; scalar_tac)]
      exact ⟨rfl, hx, Span.nil⟩
  | cons d ds ih =>
    intro a x v w hx h hds stop
    have hd : isDigit d := hds d (by simp)
    have hds' : Digits ds := fun c hc => hds c (by simp [hc])
    rw [List.cons_append] at h
    obtain ⟨j, hj, hs, hrj⟩ := advance_one fits h
    obtain ⟨h1, h2⟩ := digit_iff.mp hd
    obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (U8.sub_spec (x := d) (y := 48#u8) (by scalar_tac))
    obtain ⟨t4, ht4, ht4v⟩ := i32_max_div
    obtain ⟨t5, ht5, ht5v⟩ := i32_max_rem
    have hdv := i32_from_val i3
    have h48 : (48#u8 : Std.U8).val = 48 := rfl
    rw [h48] at hi3v
    have hd9 : d.val ≤ 57 := by scalar_tac
    have hd48 : 48 ≤ d.val := by scalar_tac
    have hsh : shift v d = v * 10 + (d.val - 48) := rfl
    have hv0 : 0 ≤ x.val := by rw [hx]; omega
    have hbig : ∀ (n : Nat), n ≤ valueFrom v (d :: ds) → (n : ℤ) > I32.max →
        ¬ (valueFrom v (d :: ds) : ℤ) ≤ I32.max := by intros; omega
    have hge : shift v d ≤ valueFrom v (d :: ds) := by rw [valueFrom_cons]; exact valueFrom_ge _ _
    have body : Parser.exponent_loop.body p.src p.remaining_depth p.content p.skip_key p.strict
        p.store p.ignored a x =
        (if x ≥ t4 then if x > t4 then ok (done (j, x, true)) else
          (if UScalar.hcast .I32 i3 > t5 then ok (done (j, x, true)) else do
            let i6 ← x * 10#i32
            let e ← i6 + UScalar.hcast .I32 i3
            ok (cont (j, e)))
         else do
          let i5 ← x * 10#i32
          let e ← i5 + UScalar.hcast .I32 i3
          ok (cont (j, e))) := by
      unfold Parser.exponent_loop.body
      simp only [byte_eq, h, List.head?_cons, bind_ok, h1, h2, ite_true, hj, hi3, i32_from, ht4, ht5]
    have over_case : Parser.exponent_loop.body p.src p.remaining_depth p.content p.skip_key p.strict
        p.store p.ignored a x = ok (done (j, x, true)) → ¬ (valueFrom v (d :: ds) : ℤ) ≤ I32.max →
        ∃ b y over, Parser.exponent_loop p.src a p.remaining_depth p.content p.skip_key p.strict
          p.store p.ignored x = ok (b, y, over) ∧
          if (valueFrom v (d :: ds) : ℤ) ≤ I32.max then over = false ∧ y.val = valueFrom v (d :: ds) ∧
            Span p.src a (d :: ds) b
          else over = true ∧ ∃ d1 d2, d :: ds = d1 ++ d2 ∧ Span p.src a d1 b := by
      intro hb hn
      refine ⟨j, x, true, ?_, ?_⟩
      · unfold Parser.exponent_loop; rw [loop_unfold]; dsimp only; rw [hb, bind_ok]
      · rw [if_neg hn]; exact ⟨rfl, [d], ds, rfl, hs⟩
    have cont_case : ∀ e1 : Std.I32, e1.val = shift v d → Parser.exponent_loop.body p.src
        p.remaining_depth p.content p.skip_key p.strict p.store p.ignored a x = ok (cont (j, e1)) →
        ∃ b y over, Parser.exponent_loop p.src a p.remaining_depth p.content p.skip_key p.strict
          p.store p.ignored x = ok (b, y, over) ∧
          if (valueFrom v (d :: ds) : ℤ) ≤ I32.max then over = false ∧ y.val = valueFrom v (d :: ds) ∧
            Span p.src a (d :: ds) b
          else over = true ∧ ∃ d1 d2, d :: ds = d1 ++ d2 ∧ Span p.src a d1 b := by
      intro e1 he hb
      obtain ⟨b, y, over, hl, hc⟩ := ih j e1 (shift v d) (by rw [he]) hrj hds' stop
      refine ⟨b, y, over, ?_, ?_⟩
      · unfold Parser.exponent_loop at hl ⊢; rw [loop_unfold]; dsimp only; rw [hb, bind_ok]; exact hl
      · rw [valueFrom_cons]
        split_ifs at hc ⊢ with hle
        · exact ⟨hc.1, hc.2.1, hs.trans hc.2.2⟩
        · obtain ⟨ho, d1, d2, rfl, hsp⟩ := hc
          exact ⟨ho, d :: d1, d2, rfl, hs.trans hsp⟩
    have h10 : (10#i32 : Std.I32).val = 10 := rfl
    have hmin := i32_min
    have hmax := i32_max
    have step : ∀ (c : x.val * 10 + (d.val - 48) ≤ 2147483647) (z : Result (ControlFlow (Std.Usize × Std.I32) (Std.Usize × Std.I32 × Bool))),
        z = (do
            let i6 ← x * 10#i32
            let e ← i6 + UScalar.hcast .I32 i3
            ok (cont (j, e))) → ∃ e1 : Std.I32, e1.val = shift v d ∧ z = ok (cont (j, e1)) := by
      intro c z hz
      obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (I32.mul_spec (x := x) (y := 10#i32) (by rw [h10]; omega)
        (by rw [h10]; omega))
      obtain ⟨e, he, hev⟩ := ok_of_spec (I32.add_spec (x := i6) (y := UScalar.hcast .I32 i3)
        (by rw [hi6v, hdv, h10]; omega) (by rw [hi6v, hdv, h10]; omega))
      refine ⟨e, ?_, by rw [hz, hi6, bind_ok, he, bind_ok]⟩
      rw [hev, hi6v, hdv, h10, hsh, hi3v]; push_cast [hd48]; omega
    by_cases c1 : 214748364 ≤ x.val
    · have c1' : x ≥ t4 := by scalar_tac
      by_cases c2 : 214748364 < x.val
      · have c2' : x > t4 := by scalar_tac
        exact over_case (by rw [body]; simp only [c1', c2', ite_true])
          (hbig _ hge (by rw [hsh, hmax]; omega))
      · have c2' : ¬ x > t4 := by scalar_tac
        by_cases c3 : 7 < d.val - 48
        · have c3' : UScalar.hcast .I32 i3 > t5 := by scalar_tac
          exact over_case (by rw [body]; simp only [c1', c2', c3', ite_true, ite_false])
            (hbig _ hge (by rw [hsh, hmax]; omega))
        · have c3' : ¬ UScalar.hcast .I32 i3 > t5 := by scalar_tac
          obtain ⟨e1, he1, hz⟩ := step (by omega) _ rfl
          exact cont_case e1 he1 (by rw [body]; simp only [c1', c2', c3', ite_true, ite_false]; exact hz)
    · have c1' : ¬ x ≥ t4 := by scalar_tac
      obtain ⟨e1, he1, hz⟩ := step (by omega) _ rfl
      exact cont_case e1 he1 (by rw [body]; simp only [c1', ite_false]; exact hz)

theorem num_long_loop (p : Parser) (fits : Fits p.src) : ∀ (ds : Text) (a : Std.Usize) (x : Std.I32)
    {w : Text}, rest p.src a = ds ++ w → Digits ds → Stopped isDigit w → 0 ≤ x.val →
    ∃ b y, Parser.long_integer_loop p.src a p.remaining_depth p.content p.skip_key p.strict
      p.store p.ignored x = ok (b, y) ∧ Span p.src a ds b ∧ y.val = min (x.val + ds.length) I32.max := by
  intro ds
  induction ds with
  | nil =>
    intro a x w h _ stop hx
    refine ⟨a, x, ?_, Span.nil, ?_⟩
    · unfold Parser.long_integer_loop
      rw [loop_unfold]
      unfold Parser.long_integer_loop.body
      rw [List.nil_append] at h
      simp only [byte_eq, h, bind_ok]
      cases w with
      | nil => simp
      | cons b w =>
        have hb := stop b (by simp); rw [digit_iff] at hb
        by_cases h1 : 48#u8 ≤ b
        · have h2 : ¬ b ≤ 57#u8 := fun h2 => hb ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
    · have : x.val ≤ I32.max := by scalar_tac
      simp only [List.length_nil, Nat.cast_zero, Int.add_zero]; omega
  | cons d ds ih =>
    intro a x w h hds stop hx
    have hd : isDigit d := hds d (by simp)
    have hds' : Digits ds := fun c hc => hds c (by simp [hc])
    rw [List.cons_append] at h
    obtain ⟨j, hj, hs, hrj⟩ := advance_one fits h
    obtain ⟨h1, h2⟩ := digit_iff.mp hd
    have hmax := i32_max
    have he1v : (core.num.I32.saturating_add x 1#i32).val = min (x.val + 1) I32.max := by
      rw [saturating_add_val, saturate, i32_min, hmax]
      have : (1#i32 : Std.I32).val = 1 := rfl
      rw [this]; omega
    obtain ⟨b, y, hl, hsp, hy⟩ := ih j (core.num.I32.saturating_add x 1#i32) hrj hds' stop
      (by rw [he1v]; omega)
    refine ⟨b, y, ?_, hs.trans hsp, ?_⟩
    · have hb : Parser.long_integer_loop.body p.src p.remaining_depth p.content p.skip_key p.strict
          p.store p.ignored a x = ok (cont (j, core.num.I32.saturating_add x 1#i32)) := by
        unfold Parser.long_integer_loop.body
        simp only [byte_eq, h, List.head?_cons, bind_ok, h1, h2, ite_true, hj, lift]
      unfold Parser.long_integer_loop at hl ⊢
      rw [loop_unfold]; dsimp only
      rw [hb, bind_ok]
      exact hl
    · rw [hy, he1v, List.length_cons]; push_cast; omega

theorem num_dec_loop (p : Parser) (fits : Fits p.src) : ∀ (ds : Text) (a : Std.Usize) (S : Std.U64)
    (x : Std.I32) {w : Text}, rest p.src a = ds ++ w → Digits ds → Stopped isDigit w →
    ∃ b S' y over, Parser.decimal_loop p.src a p.remaining_depth p.content p.skip_key p.strict
      p.store p.ignored S x = ok (b, S', y, over) ∧
      S'.val = (significand S.val ds).1 ∧ y.val = max I32.min (x.val - (significand S.val ds).2) ∧
      Span p.src a (ds.take (significand S.val ds).2) b ∧
      (over = false → (significand S.val ds).2 = ds.length) := by
  intro ds
  induction ds with
  | nil =>
    intro a S x w h _ stop
    have hx0 : (I32.min : ℤ) ≤ x.val := by scalar_tac
    refine ⟨a, S, x, false, ?_, rfl, by simp only [significand_nil, Nat.cast_zero, Int.sub_zero]; omega,
      by simp [significand_nil]; exact Span.nil,
      fun _ => rfl⟩
    unfold Parser.decimal_loop
    rw [loop_unfold]
    unfold Parser.decimal_loop.body
    rw [List.nil_append] at h
    simp only [byte_eq, h, bind_ok]
    cases w with
    | nil => simp
    | cons b w =>
      have hb := stop b (by simp); rw [digit_iff] at hb
      by_cases h1 : 48#u8 ≤ b
      · have h2 : ¬ b ≤ 57#u8 := fun h2 => hb ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  | cons d ds ih =>
    intro a S x w h hds stop
    have hx0 : (I32.min : ℤ) ≤ x.val := by scalar_tac
    have hxm : x.val ≤ (I32.max : ℤ) := by scalar_tac
    have hd : isDigit d := hds d (by simp)
    have hds' : Digits ds := fun c hc => hds c (by simp [hc])
    rw [List.cons_append] at h
    obtain ⟨j, hj, hs, hrj⟩ := advance_one fits h
    obtain ⟨h1, h2⟩ := digit_iff.mp hd
    obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec (U8.sub_spec (x := d) (y := 48#u8) (by scalar_tac))
    have h48 : (48#u8 : Std.U8).val = 48 := rfl
    rw [h48] at hi2v
    have hd9 : d.val ≤ 57 := by scalar_tac
    have hd48 : 48 ≤ d.val := by scalar_tac
    have hd1v : (core.convert.num.FromU64U8.from i2).val = d.val - 48 := by
      rw [core.convert.num.FromU64U8.from_val_eq, hi2v]
    obtain ⟨t3, ht3, ht3v⟩ := u64_max_div
    obtain ⟨t4, ht4, ht4v⟩ := u64_max_rem
    have hsh : shift S.val d = S.val * 10 + (d.val - 48) := rfl
    have hmax := u64_max
    have body : Parser.decimal_loop.body p.src p.remaining_depth p.content p.skip_key p.strict
        p.store p.ignored a S x =
        (if S ≥ t3 then if S > t3 then ok (done (a, S, x, true)) else
          (if core.convert.num.FromU64U8.from i2 > t4 then ok (done (a, S, x, true)) else do
            let i5 ← a + 1#usize
            let i6 ← S * 10#u64
            let significand1 ← i6 + core.convert.num.FromU64U8.from i2
            let after_point1 ← lift (core.num.I32.saturating_sub x 1#i32)
            ok (cont (i5, significand1, after_point1)))
         else do
          let i4 ← a + 1#usize
          let i5 ← S * 10#u64
          let significand1 ← i5 + core.convert.num.FromU64U8.from i2
          let after_point1 ← lift (core.num.I32.saturating_sub x 1#i32)
          ok (cont (i4, significand1, after_point1))) := by
      unfold Parser.decimal_loop.body
      simp only [byte_eq, h, List.head?_cons, bind_ok, h1, h2, ite_true, hi2, lift, ht3, ht4]
    have over_case : Parser.decimal_loop.body p.src p.remaining_depth p.content p.skip_key p.strict
        p.store p.ignored a S x = ok (done (a, S, x, true)) → U64.max < shift S.val d →
        ∃ b S' y over, Parser.decimal_loop p.src a p.remaining_depth p.content p.skip_key p.strict
          p.store p.ignored S x = ok (b, S', y, over) ∧
          S'.val = (significand S.val (d :: ds)).1 ∧
            y.val = max I32.min (x.val - (significand S.val (d :: ds)).2) ∧
          Span p.src a ((d :: ds).take (significand S.val (d :: ds)).2) b ∧
          (over = false → (significand S.val (d :: ds)).2 = (d :: ds).length) := by
      intro hb hn
      refine ⟨a, S, x, true, ?_, ?_⟩
      · unfold Parser.decimal_loop; rw [loop_unfold]; dsimp only; rw [hb, bind_ok]
      · rw [significand_over _ hn]; simp only [List.take_zero, Nat.cast_zero, Int.sub_zero]
        exact ⟨by simp, by omega, Span.nil, by simp⟩
    have h10 : (10#u64 : Std.U64).val = 10 := rfl
    have h1i : (1#i32 : Std.I32).val = 1 := rfl
    have hmin := i32_min
    have cont_case : shift S.val d ≤ U64.max → ∀ z, z = (do
            let i5 ← a + 1#usize
            let i6 ← S * 10#u64
            let significand1 ← i6 + core.convert.num.FromU64U8.from i2
            let after_point1 ← lift (core.num.I32.saturating_sub x 1#i32)
            ok (cont (i5, significand1, after_point1))) →
        Parser.decimal_loop.body p.src p.remaining_depth p.content p.skip_key p.strict
          p.store p.ignored a S x = z →
        ∃ b S' y over, Parser.decimal_loop p.src a p.remaining_depth p.content p.skip_key p.strict
          p.store p.ignored S x = ok (b, S', y, over) ∧
          S'.val = (significand S.val (d :: ds)).1 ∧
            y.val = max I32.min (x.val - (significand S.val (d :: ds)).2) ∧
          Span p.src a ((d :: ds).take (significand S.val (d :: ds)).2) b ∧
          (over = false → (significand S.val (d :: ds)).2 = (d :: ds).length) := by
      intro hle z hz hb
      obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (U64.mul_spec (x := S) (y := 10#u64) (by rw [h10]; omega))
      obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (U64.add_spec (x := i6)
        (y := core.convert.num.FromU64U8.from i2) (by rw [hi6v, hd1v, h10]; omega))
      have ha1v : (core.num.I32.saturating_sub x 1#i32).val = max I32.min (x.val - 1) := by
        rw [saturating_sub_val, saturate, h1i]; omega
      have hs1' : s1.val = shift S.val d := by rw [hs1v, hi6v, hd1v, h10, hsh]
      obtain ⟨b, S', y, over, hl, hS', hy, hsp, hov⟩ :=
        ih j s1 (core.num.I32.saturating_sub x 1#i32) hrj hds' stop
      have hsig : significand S.val (d :: ds) =
          ((significand (shift S.val d) ds).1, (significand (shift S.val d) ds).2 + 1) := by
        simp only [significand, hle, ite_true]
      refine ⟨b, S', y, over, ?_, ?_⟩
      · unfold Parser.decimal_loop at hl ⊢
        rw [loop_unfold]; dsimp only
        rw [hb, hz, hj, bind_ok, hi6, bind_ok, hs1, bind_ok]; simp only [lift, bind_ok]
        exact hl
      · rw [hsig]; rw [hs1'] at hS' hy hsp hov
        refine ⟨hS', ?_, ?_, ?_⟩
        · rw [hy, ha1v]; push_cast; omega
        · simpa using hs.trans hsp
        · intro ho; rw [hov ho]; simp
    by_cases c1 : 1844674407370955161 ≤ S.val
    · have c1' : S ≥ t3 := by scalar_tac
      by_cases c2 : 1844674407370955161 < S.val
      · have c2' : S > t3 := by scalar_tac
        exact over_case (by rw [body]; simp only [c1', c2', ite_true]) (by rw [hsh]; omega)
      · have c2' : ¬ S > t3 := by scalar_tac
        by_cases c3 : 5 < d.val - 48
        · have c3' : core.convert.num.FromU64U8.from i2 > t4 := by scalar_tac
          exact over_case (by rw [body]; simp only [c1', c2', c3', ite_true, ite_false])
            (by rw [hsh]; omega)
        · have c3' : ¬ core.convert.num.FromU64U8.from i2 > t4 := by scalar_tac
          exact cont_case (by rw [hsh]; omega) _ rfl
            (by rw [body]; simp only [c1', c2', c3', ite_true, ite_false])
    · have c1' : ¬ S ≥ t3 := by scalar_tac
      exact cont_case (by rw [hsh]; omega) _ rfl (by rw [body]; simp only [c1', ite_false])

theorem num_bind_of {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : β}
    (hx : x = ok a) (hf : f a = ok y) : Std.bind x f = ok y := by rw [hx, bind_ok]; exact hf

theorem num_float_value (q : Parser) {positive : Bool} {s : Std.U64} {x : Std.I32} {S E f}
    (hv : Valued positive S E f) (hs : s.val = S) (hx : x.val = E) :
    Parser.float_value q positive s x = ok (.Ok f) := by
  obtain ⟨s', x', hs', hx', hf⟩ := hv
  have e1 : s' = s := UScalar.eq_of_val_eq (by rw [hs', hs])
  have e2 : x' = x := IScalar.eq_of_val_eq (by rw [hx', hx])
  subst e1 e2
  unfold Parser.float_value; rw [hf, bind_ok]

theorem num_exp_tail {p : Parser} {positive pe : Bool} {sig : Std.U64} {start : Std.I32} {f : F64}
    {i1 : Std.Usize} {d : Std.U8} {sign ds r : Text} {S : Nat} {E : ℤ} (fits : Fits p.src)
    (h : rest p.src i1 = d :: (ds ++ r)) (hd : isDigit d) (hds : Digits ds) (stop : Stopped isDigit r)
    (hpe : pe = false ↔ sign = [0x2D#u8])
    (hcase : if (valueFrom 0 (d :: ds) : ℤ) ≤ I32.max then
      S = sig.val ∧ E = saturate (if sign = [0x2D#u8] then start.val - valueFrom 0 (d :: ds)
        else start.val + valueFrom 0 (d :: ds))
      else (sig.val = 0 ∨ sign = [0x2D#u8]) ∧ S = 0 ∧ E = 0)
    (hv : Valued positive S E f) :
    ∃ j, (do
      let o1 ← Parser.byte { p with pos := i1 }
      match o1 with
      | none =>
        let e ← Parser.error { p with pos := i1 } error.Syntax.EofWhileParsingValue
        ok (core.result.Result.Err e, { p with pos := i1 })
      | some first =>
        let i2 ← i1 + 1#usize
        if 48#u8 <= first then
          if first <= 57#u8 then do
            let i3 ← first - 48#u8
            let exponent ← I32.Insts.CoreConvertFromU8.from i3
            let (i4, exponent1, overflows) ←
              Parser.exponent_loop p.src i2 p.remaining_depth p.content p.skip_key p.strict
                p.store p.ignored exponent
            if overflows then
              Parser.exponent_overflow { p with pos := i4 } positive (sig = 0#u64) pe
            else do
              let exponent2 ←
                if pe then ok (core.num.I32.saturating_add start exponent1)
                else ok (core.num.I32.saturating_sub start exponent1)
              let r ← Parser.float_value { p with pos := i4 } positive sig exponent2
              ok (r, { p with pos := i4 })
          else do
            let e ← Parser.error { p with pos := i2 } error.Syntax.InvalidNumber
            ok (core.result.Result.Err e, { p with pos := i2 })
        else do
          let e ← Parser.error { p with pos := i2 } error.Syntax.InvalidNumber
          ok (core.result.Result.Err e, { p with pos := i2 })) = ok (.Ok f, { p with pos := j }) ∧
      Span p.src i1 (d :: ds) j := by
  obtain ⟨i2, hi2, hs2, hr2⟩ := advance_one fits h
  obtain ⟨h1, h2⟩ := digit_iff.mp hd
  obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (U8.sub_spec (x := d) (y := 48#u8) (by scalar_tac))
  have h48 : (48#u8 : Std.U8).val = 48 := rfl
  rw [h48] at hi3v
  have hv0 : valueFrom 0 (d :: ds) = valueFrom (d.val - 48) ds := by
    rw [valueFrom_cons]; simp [shift]
  rw [hv0] at hcase
  obtain ⟨i4, y, over, hl, hc⟩ := num_exp_loop p fits ds i2 (UScalar.hcast .I32 i3) (d.val - 48)
    (by rw [i32_from_val, hi3v]) hr2 hds stop
  simp only [byte_eq, h, List.head?_cons, bind_ok, hi2, h1, h2, ite_true, hi3, i32_from, hl]
  by_cases hle : (valueFrom (d.val - 48) ds : ℤ) ≤ I32.max
  · rw [if_pos hle] at hc hcase
    obtain ⟨rfl, hy, hsp⟩ := hc
    obtain ⟨rfl, rfl⟩ := hcase
    refine ⟨i4, ?_, by simpa using hs2.trans hsp⟩
    simp only [uncurry_apply_pair]
    cases pe
    · simp only [Bool.false_eq_true, ite_false, bind_ok]
      rw [num_float_value _ hv rfl (by rw [saturating_sub_val, hy, if_pos (hpe.mp rfl)]), bind_ok]
    · have hne : sign ≠ [0x2D#u8] := fun e => by simpa using hpe.mpr e
      simp only [ite_true, bind_ok]
      rw [num_float_value _ hv rfl (by rw [saturating_add_val, hy, if_neg hne]), bind_ok]
      simp only [Bool.false_eq_true, ite_false]
  · rw [if_neg hle] at hc hcase
    obtain ⟨rfl, d1, d2, rfl, hsp⟩ := hc
    obtain ⟨hz, rfl, rfl⟩ := hcase
    have hr4 : rest p.src i4 = d2 ++ r := by
      have := hsp.1; rw [hr2, List.append_assoc] at this; exact (List.append_cancel_left this).symm
    obtain ⟨k, hk, hsk, -⟩ := digits_complete fits d2 i4 hr4
      (fun c hc => hds c (by simp [hc])) stop
    refine ⟨k, ?_, by simpa using hs2.trans (hsp.trans hsk)⟩
    simp only [uncurry_apply_pair, ite_true]
    unfold Parser.exponent_overflow
    by_cases hz0 : sig = 0#u64
    · simp only [hz0, decide_true, ite_true, as_bytes_bind, hk, bind_ok]
      rw [num_float_value _ hv rfl rfl, bind_ok]
    · have hs : sign = [0x2D#u8] := hz.resolve_left (fun e => hz0 (UScalar.eq_of_val_eq e))
      have hpf : pe = false := hpe.mpr hs
      subst hpf
      simp only [hz0, decide_false, Bool.false_eq_true, ite_false, as_bytes_bind, hk, bind_ok]
      rw [num_float_value _ hv rfl rfl, bind_ok]

theorem num_exponent {p : Parser} {positive : Bool} {sig : Std.U64} {start : Std.I32} {f : F64}
    {mark : Std.U8} {e r : Text} {S : Nat} {E : ℤ} (fits : Fits p.src)
    (h : rest p.src p.pos = mark :: (e ++ r))
    (stop : Stopped isDigit r) (he : ExpTail sig.val start.val e S E) (hv : Valued positive S E f) :
    ∃ j, Parser.exponent p positive sig start = ok (.Ok f, { p with pos := j }) ∧
      Span p.src p.pos (mark :: e) j := by
  obtain ⟨sign, ds, rfl, hsign, hne, hds, hcase⟩ := he
  obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd : isDigit d := hds d (by simp)
  have hds' : Digits ds' := fun c hc => hds c (by simp [hc])
  obtain ⟨j1, hj1, hs1, hr1⟩ := advance_one fits h
  unfold Parser.exponent
  rw [hj1, bind_ok, byte_eq, bind_ok]
  rcases hsign with rfl | rfl | rfl
  · obtain ⟨j, hj, hsp⟩ := num_exp_tail (sign := []) (pe := true) fits (by simpa using hr1) hd hds'
      stop (by simp) hcase hv
    refine ⟨j, ?_, by simpa using hs1.trans hsp⟩
    refine num_bind_of (a := (j1, true)) ?_ ?_
    · simp only [hr1, List.nil_append, List.cons_append, List.head?_cons]
      split
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
      · rfl
    · exact hj
  · obtain ⟨j2, hj2, hs2, hr2⟩ := advance_one fits (by simpa using hr1)
    obtain ⟨j, hj, hsp⟩ := num_exp_tail (sign := [0x2D#u8]) (pe := false) fits hr2 hd hds'
      stop (by simp) hcase hv
    refine ⟨j, ?_, by simpa using hs1.trans (hs2.trans hsp)⟩
    refine num_bind_of (a := (j2, false)) ?_ ?_
    · simp only [hr1, List.nil_append, List.cons_append, List.head?_cons]
      split
      all_goals first
        | (rw [hj2, bind_ok]; done)
        | (rename_i h; exact absurd h (by decide))
        | (rename_i h1 h2; exact absurd rfl h1)
        | (rename_i h1 h2; exact absurd rfl h2)
    · exact hj
  · obtain ⟨j2, hj2, hs2, hr2⟩ := advance_one fits (by simpa using hr1)
    obtain ⟨j, hj, hsp⟩ := num_exp_tail (sign := [0x2B#u8]) (pe := true) fits hr2 hd hds'
      stop (by simp) hcase hv
    refine ⟨j, ?_, by simpa using hs1.trans (hs2.trans hsp)⟩
    refine num_bind_of (a := (j2, true)) ?_ ?_
    · simp only [hr1, List.nil_append, List.cons_append, List.head?_cons]
      split
      all_goals first
        | (rw [hj2, bind_ok]; done)
        | (rename_i h; exact absurd h (by decide))
        | (rename_i h1 h2; exact absurd rfl h1)
        | (rename_i h1 h2; exact absurd rfl h2)
    · exact hj

theorem num_stop_digit {r : Text} (stop : Stopped continues r) : Stopped isDigit r :=
  stop.mono fun _ hb => .inl hb

/-- What can follow a fraction's digits or an integer's: an `e` or `E`, or the end of the number. -/
theorem num_exp_parts {p : Parser} {positive : Bool} {sig : Std.U64} {x : Std.I32} {f : F64}
    {e r : Text} {S : Nat} {E : ℤ} (fits : Fits p.src) (h : rest p.src p.pos = e ++ r)
    (stop : Stopped continues r) (he : ExpParts sig.val x.val e S E) (hv : Valued positive S E f) :
    ∃ j, (do
      let o ← Parser.byte p
      match o with
      | none => do
        let r ← Parser.float_value p positive sig x
        ok (r, p)
      | some i2 =>
        match i2 with
        | 101#uscalar => Parser.exponent p positive sig x
        | 69#uscalar => Parser.exponent p positive sig x
        | _ => do
          let r ← Parser.float_value p positive sig x
          ok (r, p)) = ok (.Ok f, { p with pos := j }) ∧ Span p.src p.pos e j := by
  rcases he with ⟨rfl, rfl, rfl⟩ | ⟨mark, e', rfl, hm, het⟩
  · refine ⟨p.pos, ?_, Span.nil⟩
    rw [byte_eq, bind_ok, h, List.nil_append]
    cases r with
    | nil => simp only [List.head?_nil]; rw [num_float_value _ hv rfl rfl, bind_ok]
    | cons b r =>
      have hb : ¬ continues b := stop b (by simp)
      simp only [List.head?_cons]
      split
      · exact absurd (.inr (.inr (.inl rfl))) hb
      · exact absurd (.inr (.inr (.inr rfl))) hb
      · rw [num_float_value _ hv rfl rfl, bind_ok]
  · obtain ⟨j, hj, hsp⟩ := num_exponent fits (by rw [h]; rfl) (num_stop_digit stop) het hv
    refine ⟨j, ?_, hsp⟩
    rw [byte_eq, bind_ok, h]
    rcases hm with rfl | rfl
    · simp only [List.cons_append, List.head?_cons]; exact hj
    · simp only [List.cons_append, List.head?_cons]; exact hj

theorem num_sig_le (v : Nat) (ds : Text) : (significand v ds).2 ≤ ds.length := by
  induction ds generalizing v with
  | nil => simp [significand_nil]
  | cons d ds ih =>
    simp only [significand]
    split
    · have := ih (shift v d); simp; omega
    · simp

theorem num_decimal {p : Parser} {positive : Bool} {sig : Std.U64} {before : Std.I32} {f : F64}
    {t r : Text} {S : Nat} {E : ℤ} (fits : Fits p.src)
    (h : rest p.src p.pos = 0x2E#u8 :: (t ++ r)) (stop : Stopped continues r)
    (hb0 : 0 ≤ before.val)
    (ht : FracTail sig.val before.val t S E) (hv : Valued positive S E f) :
    ∃ j, Parser.decimal p positive sig before = ok (.Ok f, { p with pos := j }) ∧
      Span p.src p.pos (0x2E#u8 :: t) j := by
  obtain ⟨ds, e, rfl, hne, hds, hexp⟩ := ht
  obtain ⟨j0, hj0, hs0, hr0⟩ := advance_one fits h
  rw [List.append_assoc] at hr0
  have stopE : Stopped isDigit (e ++ r) := by
    rcases hexp with ⟨rfl, -, -⟩ | ⟨mark, e', rfl, hm, -⟩
    · exact num_stop_digit stop
    · exact .cons (mark_not hm).1
  have hmin := i32_min
  have hmax := i32_max
  obtain ⟨b, S', y, over, hl, hS', hy, hsp, hov⟩ := num_dec_loop p fits ds j0 sig 0#i32 hr0 hds stopE
  have h0 : (0#i32 : Std.I32).val = 0 := rfl
  rw [h0] at hy
  have hk := num_sig_le sig.val ds
  obtain ⟨ex, hex, hexv⟩ := ok_of_spec (I32.add_spec (x := before) (y := y)
    (by rw [hy]; omega) (by rw [hy]; scalar_tac))
  have hexv' : ex.val = before.val + max I32.min (-((significand sig.val ds).2 : ℤ)) := by
    rw [hexv, hy]; omega
  have hexp' : ExpParts S'.val ex.val e S E := by rw [hS', hexv']; exact hexp
  have hrb : rest p.src b = ds.drop (significand sig.val ds).2 ++ (e ++ r) := by
    have := hsp.1
    rw [hr0] at this
    conv at this => lhs; rw [← List.take_append_drop (significand sig.val ds).2 ds]
    rw [List.append_assoc] at this
    exact (List.append_cancel_left this).symm
  have hdd : Digits (ds.drop (significand sig.val ds).2) := fun c hc => hds c (List.mem_of_mem_drop hc)
  have e1 : [0x2E#u8] ++ (ds.take (significand sig.val ds).2 ++ (ds.drop (significand sig.val ds).2 ++ e))
      = 0x2E#u8 :: (ds ++ e) := by rw [← List.append_assoc (List.take _ ds), List.take_append_drop]; rfl
  unfold Parser.decimal
  rw [hj0, bind_ok, hl, bind_ok]
  simp only [uncurry_apply_pair]
  cases over
  · have hkl := hov rfl
    have hy0 : y ≠ 0#i32 := by
      intro e0; rw [e0, h0, hkl] at hy
      have : 0 < ds.length := List.length_pos_iff.mpr hne
      omega
    simp only [Bool.false_eq_true, ite_false, hy0]
    rw [hex, bind_ok]
    rw [hkl, List.drop_length, List.nil_append] at hrb
    obtain ⟨j, hj, hsj⟩ := num_exp_parts (p := { p with pos := b }) fits hrb stop hexp' hv
    refine ⟨j, hj, ?_⟩
    have := hs0.trans (hsp.trans hsj)
    rw [hkl, List.take_length] at this
    simpa using this
  · simp only [ite_true]
    rw [hex, bind_ok]
    unfold Parser.decimal_overflow
    rw [as_bytes_bind]
    obtain ⟨k', hk', hsk, hrk'⟩ := digits_complete fits _ b hrb hdd stopE
    rw [hk', bind_ok]
    obtain ⟨j, hj, hsj⟩ := num_exp_parts (p := { p with pos := k' }) fits hrk' stop hexp' hv
    refine ⟨j, hj, ?_⟩
    have := hs0.trans (hsp.trans (hsk.trans hsj))
    rw [e1] at this
    exact this

theorem num_long_integer {p : Parser} {positive : Bool} {sig : Std.U64} {f : F64}
    {ds t r : Text} {S : Nat} {E : ℤ} (fits : Fits p.src)
    (h : rest p.src p.pos = ds ++ (t ++ r)) (hds : Digits ds) (stop : Stopped continues r)
    (stopT : Stopped isDigit (t ++ r))
    (ht : FracParts sig.val (min (ds.length : ℤ) I32.max) t S E) (hv : Valued positive S E f) :
    ∃ j, Parser.long_integer p positive sig = ok (.Ok f, { p with pos := j }) ∧
      Span p.src p.pos (ds ++ t) j := by
  obtain ⟨b, c, hl, hsp, hc⟩ := num_long_loop p fits ds p.pos 0#i32 h hds stopT (by decide)
  have h0 : (0#i32 : Std.I32).val = 0 := rfl
  rw [h0, zero_add] at hc
  rw [← hc] at ht
  have hrb : rest p.src b = t ++ r := by
    have := hsp.1; rw [h] at this; exact (List.append_cancel_left this).symm
  unfold Parser.long_integer
  rw [hl, bind_ok]
  simp only [uncurry_apply_pair]
  rw [byte_eq, bind_ok, hrb]
  rcases ht with he | ⟨t', rfl, htt⟩
  · rcases he with ⟨rfl, rfl, rfl⟩ | ⟨mark, e', rfl, hm, het⟩
    · refine ⟨b, ?_, by simpa using hsp⟩
      cases r with
      | nil => simp only [List.nil_append, List.head?_nil]; rw [num_float_value _ hv rfl rfl, bind_ok]
      | cons b' r =>
        have hb : ¬ continues b' := stop b' (by simp)
        simp only [List.nil_append, List.head?_cons]
        split
        · exact absurd (.inr (.inl rfl)) hb
        · exact absurd (.inr (.inr (.inl rfl))) hb
        · exact absurd (.inr (.inr (.inr rfl))) hb
        · rw [num_float_value _ hv rfl rfl, bind_ok]
    · obtain ⟨j, hj, hsj⟩ := num_exponent (p := { p with pos := b }) fits (by rw [hrb]; rfl)
        (num_stop_digit stop) het hv
      refine ⟨j, ?_, hsp.trans hsj⟩
      rcases hm with rfl | rfl
      · simp only [List.cons_append, List.head?_cons]; exact hj
      · simp only [List.cons_append, List.head?_cons]; exact hj
  · obtain ⟨j, hj, hsj⟩ := num_decimal (p := { p with pos := b }) fits (by rw [hrb]; rfl) stop
      (by rw [hc, i32_max]; omega) htt hv
    refine ⟨j, ?_, hsp.trans hsj⟩
    simp only [List.cons_append, List.head?_cons]; exact hj

theorem num_negative_float {p : Parser} {sig : Std.U64} {f : F64} (hs : sig.val = 0 ∨ 2 ^ 63 < sig.val)
    (hv : Valued false sig.val 0 f) : Parser.negative_integer p sig = ok (.Ok (.F64 f)) := by
  unfold Parser.negative_integer
  have hf := num_float_value p hv rfl (rfl : (0#i32 : Std.I32).val = 0)
  rcases hs with h0 | hbig
  · have : sig = 0#u64 := UScalar.eq_of_val_eq h0
    rw [if_pos this, hf, bind_ok, branch_ok, bind_ok]
  · have hne : sig ≠ 0#u64 := fun e => by rw [e] at hbig; simp at hbig
    have hgt : sig > read.NEGATIVE_MAGNITUDE_MAX := by rw [negative_magnitude]; scalar_tac
    rw [if_neg hne, if_pos hgt, hf, bind_ok, branch_ok, bind_ok]

theorem num_negative_int {p : Parser} {sig : Std.U64} (h0 : 0 < sig.val) (h63 : sig.val ≤ 2 ^ 63) :
    ∃ v, Parser.negative_integer p sig = ok (.Ok (.I64 v)) := by
  unfold Parser.negative_integer
  have hne : sig ≠ 0#u64 := fun e => by rw [e] at h0; simp at h0
  have hle : ¬ sig > read.NEGATIVE_MAGNITUDE_MAX := by rw [negative_magnitude]; scalar_tac
  rw [if_neg hne, if_neg hle]
  obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (U64.sub_spec (x := sig) (y := 1#u64) (by scalar_tac))
  have h1 : (1#u64 : Std.U64).val = 1 := rfl
  rw [h1] at hi1v
  have hc : (UScalar.hcast .I64 i1).val = i1.val := by
    rw [UScalar.hcast_val_eq]
    simp only [IScalarTy.numBits]
    rw [_root_.Int.bmod_eq_of_le] <;> omega
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (HNeg.hNeg.step (UScalar.hcast .I64 i1) (by
    intro e; rw [hc] at e
    have : IScalar.min IScalarTy.I64 = -9223372036854775808 := by scalar_tac
    rw [this] at e; omega))
  have h1' : (1#i64 : Std.I64).val = 1 := rfl
  obtain ⟨i4, hi4, -⟩ := ok_of_spec (I64.sub_spec (x := z) (y := 1#i64) (by rw [hzv, hc, h1']; scalar_tac)
    (by rw [hzv, hc, h1']; scalar_tac))
  refine ⟨i4, ?_⟩
  rw [hi1, bind_ok]
  simp only [lift, bind_ok]
  rw [hz, bind_ok, hi4, bind_ok]

/-- An integer's tail: the integer, or its fraction and exponent. -/
theorem num_after_integer {p : Parser} {positive : Bool} {sig : Std.U64} {t r : Text}
    {m0 : number.Num} (fits : Fits p.src) (h : rest p.src p.pos = t ++ r)
    (stop : Stopped continues r) (ha : AfterValue positive sig t m0) :
    ∃ m j, Parser.after_integer p positive sig = ok (.Ok m, { p with pos := j }) ∧
      Span p.src p.pos t j ∧ (m = m0 ∨ (∃ x, m = .U64 x) ∨ ∃ v, m = .I64 v) := by
  have plain : t = [] → ∃ m, (if positive = true then ok (core.result.Result.Ok (number.Num.U64 sig), p)
      else do
        let r ← Parser.negative_integer p sig
        ok (r, p)) = ok (.Ok m, p) ∧ (m = m0 ∨ (∃ x, m = .U64 x) ∨ ∃ v, m = .I64 v) := by
    intro ht
    cases positive
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hs : sig.val = 0 ∨ 2 ^ 63 < sig.val
      · cases m0 with
        | U64 x => exact absurd ha.1 (by simp)
        | I64 v => obtain ⟨-, -, h0, h63, -⟩ := ha; omega
        | F64 f =>
          obtain ⟨S, E, hfp, hf⟩ := ha
          subst ht
          rcases hfp with (⟨-, rfl, rfl⟩ | ⟨mark, e', he, -⟩) | ⟨t', he, -⟩
          · exact ⟨_, by rw [num_negative_float hs hf, bind_ok], .inl rfl⟩
          · cases he
          · cases he
      · obtain ⟨v, hv⟩ := num_negative_int (p := p) (sig := sig) (by omega) (by omega)
        exact ⟨_, by rw [hv, bind_ok], .inr (.inr ⟨v, rfl⟩)⟩
    · exact ⟨_, by simp only [ite_true], .inr (.inl ⟨sig, rfl⟩)⟩
  -- The tail when it is a fraction or exponent: a float.
  have float : ∀ {f : F64} {q : Parser}, m0 = .F64 f → (do
      let (r, self1) ← (ok (core.result.Result.Ok f, q) : Result ((core.result.Result F64 error.Error) × Parser))
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (number.Num.F64 val), self1)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            number.Num (core.convert.FromSame error.Error) residual
        ok (r1, self1)) = ok (.Ok m0, q) := by
    intro f q hm
    rw [bind_ok]; simp only [uncurry_apply_pair]; rw [branch_ok, bind_ok, hm]
  unfold Parser.after_integer
  rw [byte_eq, bind_ok, h]
  cases t with
  | nil =>
    obtain ⟨m, hm, hor⟩ := plain rfl
    refine ⟨m, p.pos, ?_, Span.nil, hor⟩
    cases r with
    | nil => simp only [List.nil_append, List.head?_nil]; exact hm
    | cons b' r =>
      have hb : ¬ continues b' := stop b' (by simp)
      simp only [List.nil_append, List.head?_cons]
      split
      · exact absurd (.inr (.inl rfl)) hb
      · exact absurd (.inr (.inr (.inl rfl))) hb
      · exact absurd (.inr (.inr (.inr rfl))) hb
      · exact hm
  | cons c t' =>
    cases m0 with
    | U64 x => exact absurd ha.2.1 (by simp)
    | I64 v => exact absurd ha.2.1 (by simp)
    | F64 f =>
      obtain ⟨S, E, hfp, hf⟩ := ha
      have h0 : (0#i32 : Std.I32).val = 0 := rfl
      rcases hfp with (⟨he, -, -⟩ | ⟨mark, e', he, hm, het⟩) | ⟨t'', he, htt⟩
      · cases he
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [← h0] at het
        obtain ⟨j, hj, hsj⟩ := num_exponent (p := p) (start := 0#i32) fits (by rw [h]; rfl)
          (num_stop_digit stop) het hf
        refine ⟨_, j, ?_, hsj, .inl rfl⟩
        rcases hm with rfl | rfl
        · simp only [List.cons_append, List.head?_cons]; rw [hj]; exact float rfl
        · simp only [List.cons_append, List.head?_cons]; rw [hj]; exact float rfl
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [← h0] at htt
        obtain ⟨j, hj, hsj⟩ := num_decimal (p := p) (before := 0#i32) fits (by rw [h]; rfl) stop
          (by rw [h0]) htt hf
        refine ⟨_, j, ?_, hsj, .inl rfl⟩
        simp only [List.cons_append, List.head?_cons]; rw [hj]; exact float rfl

theorem num_prefix {d : Std.U8} : ∀ {a x b y : Text}, a ++ d :: x = b ++ y → Digits a → isDigit d →
    Digits b → Stopped isDigit y → ∃ b2, b = a ++ d :: b2 ∧ x = b2 ++ y := by
  intro a
  induction a with
  | nil =>
    intro x b y h _ hd hb hy
    cases b with
    | nil => rw [List.nil_append, List.nil_append] at h; exact absurd hd (hy d (by simp [← h]))
    | cons c b =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, rfl, rfl⟩
  | cons c a ih =>
    intro x b y h ha hd hb hy
    cases b with
    | nil =>
      rw [List.nil_append] at h
      exact absurd (ha c (by simp)) (hy c (by simp [← h]))
    | cons c' b =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨b2, rfl, rfl⟩ := ih h (fun z hz => ha z (by simp [hz])) hd
        (fun z hz => hb z (by simp [hz])) hy
      exact ⟨b2, rfl, rfl⟩

theorem num_value_mono {v : Nat} {a b : Text} : valueFrom v a ≤ valueFrom v (a ++ b) := by
  rw [valueFrom_append]; exact valueFrom_ge _ _

/-- An integer within a `u64`: `integer` reads its digits and goes on to `after_integer`. -/
theorem num_int_fits {p : Parser} {positive : Bool} {i w : Text} (fits : Fits p.src)
    (h : rest p.src p.pos = i ++ w) (hi : Int i) (stop : Stopped isDigit w)
    (hle : valueFrom 0 i ≤ U64.max) :
    ∃ j sig, sig.val = valueFrom 0 i ∧ Span p.src p.pos i j ∧
      Parser.integer p positive = Parser.after_integer { p with pos := j } positive sig := by
  unfold Parser.integer
  rw [byte_eq, bind_ok, h]
  rcases hi with rfl | ⟨d, ds, rfl, h1, h9, hds⟩
  · obtain ⟨k, hk, hsk, hrk⟩ := advance_one fits h
    refine ⟨k, 0#u64, by simp [valueFrom, shift], hsk, ?_⟩
    simp only [List.cons_append, List.nil_append, List.head?_cons, hk, bind_ok]
    split
    · rw [byte_eq, bind_ok]
      rw [List.cons_append, List.nil_append] at h
      cases w with
      | nil => rw [hrk]; rfl
      | cons b w =>
        rw [hrk]
        have hb := stop b (by simp); rw [digit_iff] at hb
        by_cases c1 : 48#u8 ≤ b
        · have c2 : ¬ b ≤ 57#u8 := fun c2 => hb ⟨c1, c2⟩
          simp [c1, c2]
        · simp [c1]
    · rename_i hne; exact absurd rfl hne
  · obtain ⟨k, hk, hsk, hrk⟩ := advance_one fits h
    have hd1 : 49#u8 ≤ d := by scalar_tac
    have hd9 : d ≤ 57#u8 := by scalar_tac
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (U8.sub_spec (x := d) (y := 48#u8) (by scalar_tac))
    have h48 : (48#u8 : Std.U8).val = 48 := rfl
    rw [h48] at hi1v
    have hv0 : (core.convert.num.FromU64U8.from i1).val = shift 0 d := by
      rw [core.convert.num.FromU64U8.from_val_eq]; unfold shift; omega
    obtain ⟨x, j, over, hdg, s, hs, hdss, hxv, hc⟩ :=
      json.scan.digits_spec fits k (core.convert.num.FromU64U8.from i1)
    have hrk' : rest p.src k = ds ++ w := by simpa using hrk
    cases over
    · simp only [Bool.false_eq_true, ite_false] at hc
      have hs1 := hs.1
      rw [hrk'] at hs1
      obtain ⟨rfl, -⟩ := json.scan.split_unique hs1.symm hdss hds hc stop
      refine ⟨j, x, by rw [hxv, hv0, valueFrom_cons], by simpa using hsk.trans hs, ?_⟩
      simp only [List.cons_append, List.head?_cons, hk, bind_ok]
      split
      · exact absurd h1 (by decide)
      · simp only [hd1, hd9, ite_true, hi1, bind_ok, lift, as_bytes_bind, hdg]
        simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false]
    · simp only [ite_true] at hc
      obtain ⟨d', r', hrj, hdd, hover⟩ := hc
      have hs1 := hs.1
      rw [hrk', hrj] at hs1
      obtain ⟨b2, rfl, -⟩ := num_prefix hs1.symm hdss hdd hds stop
      exfalso
      have : valueFrom (shift 0 d) (s ++ [d']) ≤ valueFrom 0 (d :: (s ++ d' :: b2)) := by
        rw [valueFrom_cons]
        have := num_value_mono (v := shift 0 d) (a := s ++ [d']) (b := b2)
        simpa using this
      rw [hv0] at hover
      omega

/-- An integer past a `u64`: `integer` reads it as a float. -/
theorem num_int_long {p : Parser} {positive : Bool} {i t r : Text} {S : Nat} {E : ℤ} {f : F64}
    (fits : Fits p.src) (h : rest p.src p.pos = i ++ (t ++ r)) (hi : Int i)
    (stop : Stopped continues r) (stopT : Stopped isDigit (t ++ r))
    (hgt : U64.max < valueFrom 0 i)
    (ht : FracParts (significand 0 i).1 (min ((i.length - (significand 0 i).2 : Nat) : ℤ) I32.max) t S E)
    (hv : Valued positive S E f) :
    ∃ j, Parser.integer p positive = ok (.Ok (.F64 f), { p with pos := j }) ∧
      Span p.src p.pos (i ++ t) j := by
  unfold Parser.integer
  rw [byte_eq, bind_ok, h]
  rcases hi with rfl | ⟨d, ds, rfl, h1, h9, hds⟩
  · exfalso; have : valueFrom 0 [0x30#u8] = 0 := by simp [valueFrom, shift]
    rw [this] at hgt; simp at hgt
  · obtain ⟨k, hk, hsk, hrk⟩ := advance_one fits h
    have hd1 : 49#u8 ≤ d := by scalar_tac
    have hd9 : d ≤ 57#u8 := by scalar_tac
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (U8.sub_spec (x := d) (y := 48#u8) (by scalar_tac))
    have h48 : (48#u8 : Std.U8).val = 48 := rfl
    rw [h48] at hi1v
    have hv0 : (core.convert.num.FromU64U8.from i1).val = shift 0 d := by
      rw [core.convert.num.FromU64U8.from_val_eq]; unfold shift; omega
    obtain ⟨x, j, over, hdg, s, hs, hdss, hxv, hc⟩ :=
      json.scan.digits_spec fits k (core.convert.num.FromU64U8.from i1)
    have hrk' : rest p.src k = ds ++ (t ++ r) := by simpa using hrk
    cases over
    · exfalso
      simp only [Bool.false_eq_true, ite_false] at hc
      have hs1 := hs.1
      rw [hrk'] at hs1
      obtain ⟨rfl, -⟩ := json.scan.split_unique hs1.symm hdss hds hc stopT
      have := u64_le_max x
      rw [hxv, hv0, ← valueFrom_cons] at this
      omega
    · simp only [ite_true] at hc
      obtain ⟨d', r', hrj, hdd, hover⟩ := hc
      have hs1 := hs.1
      rw [hrk', hrj] at hs1
      obtain ⟨b2, rfl, hr'⟩ := num_prefix hs1.symm hdss hdd hds stopT
      rw [hr'] at hrj
      have hval : valueFrom 0 (d :: s) = x.val := by rw [valueFrom_cons, hxv, hv0]
      have hfit : valueFrom 0 (d :: s) ≤ U64.max := by rw [hval]; exact u64_le_max x
      have hover' : U64.max < shift (valueFrom 0 (d :: s)) d' := by
        rw [hval, hxv]; rw [valueFrom_append, valueFrom_cons, valueFrom_nil] at hover
        rw [hv0] at hover ⊢; exact hover
      have hsig : significand 0 (d :: (s ++ d' :: b2)) = (x.val, s.length + 1) := by
        have := significand_append (d' :: b2) hfit
        rw [List.cons_append] at this
        rw [this, significand_over _ hover', hval]; simp
      rw [hsig] at ht
      have hl : (d :: (s ++ d' :: b2)).length - (s.length + 1) = (d' :: b2).length := by
        simp only [List.length_cons, List.length_append]; omega
      rw [hl] at ht
      have hds2 : Digits (d' :: b2) := fun c hc => hds c (List.mem_append_right _ hc)
      obtain ⟨j', hj', hsj'⟩ := num_long_integer (p := { p with pos := j }) (sig := x) fits
        (by rw [hrj]; rfl) hds2 stop stopT ht hv
      refine ⟨j', ?_, by simpa using hsk.trans (hs.trans hsj')⟩
      simp only [List.cons_append, List.head?_cons, hk, bind_ok]
      split
      · exact absurd h1 (by decide)
      · simp only [hd1, hd9, ite_true, hi1, bind_ok, lift, as_bytes_bind, hdg]
        simp only [uncurry_apply_pair, ite_true]
        rw [hj', bind_ok]
        simp only [uncurry_apply_pair]
        rw [branch_ok, bind_ok]

theorem num_frac_stop {s : Nat} {x : ℤ} {t r : Text} {S : Nat} {E : ℤ} (ht : FracParts s x t S E)
    (stop : Stopped continues r) : Stopped isDigit (t ++ r) := by
  rcases ht with (⟨rfl, -, -⟩ | ⟨mark, e', rfl, hm, -⟩) | ⟨t', rfl, -⟩
  · exact num_stop_digit stop
  · exact .cons (mark_not hm).1
  · exact .cons (by decide)

/-- `integer` reads a number past its sign, and answers the value it has, or the `u64` or `i64`
an integer text also has. -/
theorem num_integer {p : Parser} {positive : Bool} {u r : Text} {m0 : number.Num}
    (fits : Fits p.src) (h : rest p.src p.pos = u ++ r) (stop : Stopped continues r)
    (hu : UnsignedValue positive u m0) :
    ∃ m j, Parser.integer p positive = ok (.Ok m, { p with pos := j }) ∧ Span p.src p.pos u j ∧
      (m = m0 ∨ (∃ x, m = .U64 x) ∨ ∃ v, m = .I64 v) := by
  have hmax := u64_max
  cases m0 with
  | U64 x =>
    obtain ⟨hp, hi, hx⟩ := hu
    obtain ⟨j, sig, hsig, hsp, heq⟩ := num_int_fits (positive := positive) fits h hi
      (num_stop_digit stop) (by rw [← hx]; exact u64_le_max x)
    have : sig = x := UScalar.eq_of_val_eq (by rw [hsig, hx])
    subst this
    obtain ⟨m, j', ha, hsp', hor⟩ := num_after_integer (p := { p with pos := j }) (t := [])
      (m0 := .U64 sig) fits (by rw [← (show rest p.src j = r from by
        have := hsp.1; rw [h] at this; exact (List.append_cancel_left this).symm)]; rfl) stop
      ⟨hp, rfl, rfl⟩
    exact ⟨m, j', by rw [heq]; exact ha, by simpa using hsp.trans hsp', hor⟩
  | I64 v =>
    obtain ⟨hp, hi, h0, h63, hv⟩ := hu
    obtain ⟨j, sig, hsig, hsp, heq⟩ := num_int_fits (positive := positive) fits h hi
      (num_stop_digit stop) (by omega)
    obtain ⟨m, j', ha, hsp', hor⟩ := num_after_integer (p := { p with pos := j }) (t := [])
      (m0 := .I64 v) fits (by rw [← (show rest p.src j = r from by
        have := hsp.1; rw [h] at this; exact (List.append_cancel_left this).symm)]; rfl) stop
      ⟨hp, rfl, by rw [hsig]; exact h0, by rw [hsig]; exact h63, by rw [hv, hsig]⟩
    exact ⟨m, j', by rw [heq]; exact ha, by simpa using hsp.trans hsp', hor⟩
  | F64 f =>
    obtain ⟨S, E, ⟨i, t, rfl, hi, hfp⟩, hf⟩ := hu
    have stopT := num_frac_stop hfp stop
    by_cases hle : valueFrom 0 i ≤ U64.max
    · obtain ⟨j, sig, hsig, hsp, heq⟩ := num_int_fits (positive := positive) fits
        (by rw [h, List.append_assoc]) hi stopT hle
      have hsg : significand 0 i = (sig.val, i.length) := by
        have := significand_append [] hle
        simp only [List.append_nil] at this
        rw [this, significand_nil, hsig]; simp
      rw [hsg] at hfp
      simp only [Nat.sub_self, Nat.cast_zero] at hfp
      rw [show min (0 : ℤ) I32.max = 0 by rw [i32_max]; decide] at hfp
      obtain ⟨m, j', ha, hsp', hor⟩ := num_after_integer (p := { p with pos := j }) (t := t)
        (m0 := .F64 f) fits (by
          have := hsp.1; rw [h, List.append_assoc] at this; exact (List.append_cancel_left this).symm)
        stop ⟨S, E, hfp, hf⟩
      exact ⟨m, j', by rw [heq]; exact ha, hsp.trans hsp', hor⟩
    · obtain ⟨j, hj, hsp⟩ := num_int_long (positive := positive) fits (by rw [h, List.append_assoc])
        hi stop stopT (by omega) hfp hf
      exact ⟨_, j, hj, hsp, .inl rfl⟩

theorem num_value_of {m : number.Num} {n : number.Number} (h : NumberOf m n) :
    value.number_value m = ok n := by
  unfold value.number_value
  cases m with
  | U64 u => rw [h]; simp only [bind_ok, number.Number.Insts.CoreConvertFromNum.from]
  | I64 i =>
    obtain ⟨hi, rfl⟩ := h
    simp only [bind_ok, number.Number.Insts.CoreConvertFromNum.from,
      show ¬ (0 ≤ i.val) from by omega, ite_false]
  | F64 f =>
    obtain ⟨h1, h2, rfl⟩ := h
    simp [core.f64.F64.is_finite, massert, h1, h2, number.Number.Insts.CoreConvertFromNum.from]

theorem num_int_head {u : Text} {i : Text} (h : u = i) (hi : Int i) : ∃ d w, u = d :: w ∧ isDigit d := by
  subst h
  rcases hi with rfl | ⟨d, ds, rfl, h1, h9, -⟩
  · exact ⟨_, _, rfl, by decide⟩
  · exact ⟨d, ds, rfl, by unfold isDigit; omega⟩

theorem num_unsigned_head {positive : Bool} {u : Text} {m : number.Num}
    (h : UnsignedValue positive u m) : ∃ d w, u = d :: w ∧ isDigit d := by
  cases m with
  | U64 x => exact num_int_head rfl h.2.1
  | I64 v => exact num_int_head rfl h.2.1
  | F64 f =>
    obtain ⟨S, E, ⟨i, t, rfl, hi, -⟩, -⟩ := h
    obtain ⟨d, w, hw, hd⟩ := num_int_head rfl hi
    exact ⟨d, w ++ t, by rw [hw]; rfl, hd⟩

/-- **A number, read.** `text_number` reads every number of RFC 8259 whose value the decoder takes
(a `u64`, an `i64`, or a finite float within range) to its end, and answers a value it has. -/
theorem text_number_complete {p : Parser} {t r : Text} (fits : Fits p.src)
    (h : scan.rest p.src p.pos = t ++ r) (ht : Number t) (stop : Stopped continues r)
    {m0 : number.Num} {n0 : number.Number} (hm0 : NumberValue t m0) (hn0 : NumberOf m0 n0) :
    ∃ m j, Parser.text_number p = ok (.Ok m, { p with pos := j }) ∧ Span p.src p.pos t j ∧
      ∃ n, value.number_value m = ok n ∧ Denotes (.num t) (.Number n) := by
  have run : ∃ m j, Parser.text_number p = ok (.Ok m, { p with pos := j }) ∧ Span p.src p.pos t j ∧
      (m = m0 ∨ (∃ x, m = .U64 x) ∨ ∃ v, m = .I64 v) := by
    unfold Parser.text_number
    rw [byte_eq, bind_ok, h]
    rcases hm0 with hu | ⟨u, rfl, hu⟩
    · obtain ⟨d, w, rfl, hd⟩ := num_unsigned_head hu
      have hne : d ≠ 0x2D#u8 := fun e => by subst e; exact absurd hd (by decide)
      obtain ⟨m, j, hj, hsp, hor⟩ := num_integer (p := { p with pos := p.pos }) fits h stop hu
      refine ⟨m, j, ?_, hsp, hor⟩
      simp only [List.cons_append, List.head?_cons, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.cmp.impls.PartialEqU8.eq, bind_ok, hne, decide_false, Bool.false_eq_true, ite_false]
      exact hj
    · rw [List.cons_append] at h
      obtain ⟨j1, hj1, hs1, hr1⟩ := advance_one fits h
      obtain ⟨m, j, hj, hsp, hor⟩ := num_integer (p := { p with pos := j1 }) fits hr1 stop hu
      refine ⟨m, j, ?_, hs1.trans hsp, hor⟩
      simp only [List.cons_append, List.head?_cons, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.cmp.impls.PartialEqU8.eq, bind_ok, decide_true, ite_true, hj1]
      exact hj
  obtain ⟨m, j, hrun, hsp, hor⟩ := run
  refine ⟨m, j, hrun, hsp, ?_⟩
  obtain ⟨-, t', hsp', hnv⟩ := text_number_sound fits hrun
  have htt : t' = t := by
    have e1 := hsp.1; have e2 := hsp'.1
    exact List.append_cancel_right (e2.symm.trans e1)
  subst htt
  rcases hor with rfl | ⟨x, rfl⟩ | ⟨v, rfl⟩
  · exact ⟨n0, num_value_of hn0, .num hm0 hn0⟩
  · have hval : value.number_value (.U64 x) = ok ⟨.PosInt x⟩ := by
      unfold value.number_value; simp only [bind_ok, number.Number.Insts.CoreConvertFromNum.from]
    exact ⟨_, hval, .num hnv (number_value_sound hnv hval)⟩
  · obtain ⟨n, hval⟩ : ∃ n, value.number_value (.I64 v) = ok n := ⟨_, by
      unfold value.number_value; simp only [bind_ok, number.Number.Insts.CoreConvertFromNum.from]; rfl⟩
    exact ⟨_, hval, .num hnv (number_value_sound hnv hval)⟩
end json.read
