/-
A router status entry's `s` item (`src/dir/consensus.rs`) against `Spec.Netdoc` (dir-spec
§3.4.1): `each_arg` hands its callback the words of an item's arguments, `Words`, one after
another, and `flag_bits` returns the flag set `flagsOf` of an `s` line's words, or refuses the line
as `flagsRefusal` does. Partial correctness (`OkSpec`), as for the rest of the lexer.
-/
import AnonRpcTor.Proofs.DirKas
import AnonRpcTor.Spec.DirRelay

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false

/-! ## Words -/

theorem dropWhile_head {α : Type} (p : α → Bool) :
    ∀ (l : List α) {a : α} {t : List α}, l.dropWhile p = a :: t → p a = false
  | [], _, _, h => by simp at h
  | b :: l, a, t, h => by
    by_cases hb : p b = true
    · rw [List.dropWhile_cons_of_pos hb] at h; exact dropWhile_head p l h
    · rw [List.dropWhile_cons_of_neg hb] at h
      simp only [List.cons.injEq] at h; rw [← h.1]; simpa using hb

theorem nextArg_shorter {l w r : List Nat} (h : nextArg l = (some w, r)) : r.length < l.length := by
  unfold nextArg at h
  have hle : (List.dropWhile isWs l).length ≤ l.length := (List.dropWhile_suffix _).length_le
  revert h hle
  cases ht : List.dropWhile isWs l with
  | nil => simp
  | cons a t' =>
    intro h hle
    have hhd := dropWhile_head isWs l ht
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [hhd, Bool.not_false, List.dropWhile_cons_of_pos, List.length_drop]
    have := (List.dropWhile_suffix (fun b => !isWs b) (l := t')).length_le
    simp only [List.length_cons] at hle
    omega

theorem words_exist (l : List Nat) : ∃ ws, Words l ws := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases hn : nextArg l with
    | mk o r =>
      cases o with
      | none => exact ⟨[], .done hn⟩
      | some w =>
        obtain ⟨ws, hws⟩ := ih r.length (h ▸ nextArg_shorter hn) r rfl
        exact ⟨w :: ws, .step hn hws⟩

theorem wordsFrom_snoc {l m w r : List Nat} {ws : List (List Nat)} (h : WordsFrom l ws m)
    (hn : nextArg m = (some w, r)) : WordsFrom l (ws ++ [w]) r := by
  induction h with
  | nil => exact .step hn (.nil _)
  | step h1 _ ih => exact .step h1 (ih hn)

theorem words_append {l m : List Nat} {ws vs : List (List Nat)} (h : WordsFrom l ws m)
    (hm : Words m vs) : Words l (ws ++ vs) := by
  induction h with
  | nil => exact hm
  | step h1 _ ih => exact .step h1 (ih hm)

/-! ## `each_arg` -/

/-- `ArgsRead inst a ws a' o`: the callback, from state `a`, takes the words `ws` one after
another and ends in state `a'`. With `o = Ok` it accepted each one; with `o = Err e` it accepted
each but the last, which it refused with `e`. -/
inductive ArgsRead {A : Type} (inst : dir.args.Arguments A) :
    A → List Str → A → core.result.Result Unit dir.ParseError → Prop
  | done (a : A) : ArgsRead inst a [] a (.Ok ())
  | refuse {a a' : A} {w : Str} {e : dir.ParseError} :
      inst.argument a w = ok (.Err e, a') → ArgsRead inst a [w] a' (.Err e)
  | cons {a a1 a' : A} {w : Str} {ws : List Str} {o : core.result.Result Unit dir.ParseError} :
      inst.argument a w = ok (.Ok (), a1) → ArgsRead inst a1 ws a' o → ArgsRead inst a (w :: ws) a' o

theorem argsRead_snoc {A : Type} {inst : dir.args.Arguments A} {a a1 a2 : A} {ws : List Str}
    {w : Str} {r : core.result.Result Unit dir.ParseError} (h : ArgsRead inst a ws a1 (.Ok ()))
    (hw : inst.argument a1 w = ok (r, a2)) : ArgsRead inst a (ws ++ [w]) a2 r := by
  generalize ho : (core.result.Result.Ok () : core.result.Result Unit dir.ParseError) = o at h
  induction h with
  | done =>
    cases r with
    | Ok u => cases u; exact .cons hw (.done _)
    | Err e => exact .refuse hw
  | refuse _ => cases ho
  | cons h1 _ ih => exact .cons h1 (ih hw ho)

/-- One step of `each_arg`: no word left, or the next word and the callback's answer to it. -/
theorem argument_step_ok {A : Type} (inst : dir.args.Arguments A) (v : dir.lex.Args) (a : A)
    (ha : asciiBounded (nats v.rest.val))
    (x : core.result.Result Bool dir.ParseError × dir.lex.Args × A)
    (hx : dir.args.argument_step inst v a = ok x) :
    x.2.1.rest.val <:+ v.rest.val ∧
    match x.1 with
    | .Ok false => nextArg (nats v.rest.val) = (none, nats x.2.1.rest.val) ∧ x.2.2 = a
    | .Ok true => ∃ w : Str, nextArg (nats v.rest.val) = (some (nats w.val), nats x.2.1.rest.val) ∧
        inst.argument a w = ok (.Ok (), x.2.2)
    | .Err e => ∃ w : Str, nextArg (nats v.rest.val) = (some (nats w.val), nats x.2.1.rest.val) ∧
        inst.argument a w = ok (.Err e, x.2.2) := by
  unfold dir.args.argument_step at hx
  obtain ⟨⟨o, v1⟩, h1, hx⟩ := bind_eq_ok hx
  obtain ⟨hn, hs⟩ := okSpec_of_eq (next_arg_spec v ha) h1
  cases o with
  | none =>
    simp at hx
    subst hx
    exact ⟨hs, hn.symm, rfl⟩
  | some w =>
    obtain ⟨⟨r, a1⟩, h2, hx⟩ := bind_eq_ok hx
    obtain ⟨cf, h3, hx⟩ := bind_eq_ok hx
    cases r with
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at h3
      subst h3
      simp at hx
      subst hx
      cases u
      exact ⟨hs, w, hn.symm, h2⟩
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at h3
      subst h3
      obtain ⟨r1, h4, hx⟩ := bind_eq_ok hx
      obtain ⟨e', he, rfl⟩ := (from_residual_same _ _).mp h4
      simp at hx
      subst hx
      cases he
      exact ⟨hs, w, hn.symm, h2⟩

/-- `each_arg` that returns gave its callback the first words of the arguments, `ws`, in order;
when every word was accepted, `ws` are all the words. -/
theorem each_arg_spec {A : Type} (inst : dir.args.Arguments A) (v : dir.lex.Args) (a0 : A)
    (ha : asciiBounded (nats v.rest.val)) :
    OkSpec (dir.args.each_arg inst v a0) (fun x => ∃ ws : List Str,
      ArgsRead inst a0 ws x.2.2 x.1 ∧
      (x.1 = .Ok () → Words (nats v.rest.val) (ws.map (fun w => nats w.val))) ∧
      ∃ r, WordsFrom (nats v.rest.val) (ws.map (fun w => nats w.val)) r) := by
  unfold dir.args.each_arg dir.args.each_arg_loop
  refine (okSpec_iff _ _).mpr ?_
  intro x hx
  obtain ⟨⟨s, a', o⟩, hl, h⟩ := bind_eq_ok hx
  simp at h
  subst h
  refine loop_partial
    (fun (y : dir.lex.Args × A × core.result.Result Unit dir.ParseError × Bool) =>
      asciiBounded (nats y.1.rest.val) ∧ ∃ pre : List Str,
        (y.2.2.2 = true → y.2.2.1 = .Ok () ∧ ArgsRead inst a0 pre y.2.1 (.Ok ()) ∧
          WordsFrom (nats v.rest.val) (pre.map (fun w => nats w.val)) (nats y.1.rest.val)) ∧
        (y.2.2.2 = false → ArgsRead inst a0 pre y.2.1 y.2.2.1 ∧
          (y.2.2.1 = .Ok () → Words (nats v.rest.val) (pre.map (fun w => nats w.val))) ∧
          ∃ r, WordsFrom (nats v.rest.val) (pre.map (fun w => nats w.val)) r))
    (fun (y : Str × A × core.result.Result Unit dir.ParseError) => ∃ ws : List Str,
      ArgsRead inst a0 ws y.2.1 y.2.2 ∧
      (y.2.2 = .Ok () → Words (nats v.rest.val) (ws.map (fun w => nats w.val))) ∧
      ∃ r, WordsFrom (nats v.rest.val) (ws.map (fun w => nats w.val)) r)
    _ ?_ _ ⟨ha, [], fun _ => ⟨rfl, .done _, .nil _⟩, by simp⟩ _ hl
  rintro ⟨vx, ax, ox, opx⟩ ⟨hax, pre, hopen, hclosed⟩ r hr
  unfold dir.args.each_arg_loop.body at hr
  cases opx with
  | false =>
    simp at hr
    subst hr
    exact ⟨pre, hclosed rfl⟩
  | true =>
    obtain ⟨ho, hpre, hw⟩ := hopen rfl
    subst ho
    simp only [ite_true] at hr
    obtain ⟨⟨r1, v1, a1⟩, h1, hr⟩ := bind_eq_ok hr
    obtain ⟨hsuf, hp⟩ := argument_step_ok inst vx ax hax _ h1
    have hv1 : asciiBounded (nats v1.rest.val) := asciiBounded_infix hsuf.isInfix hax
    rcases r1 with (_ | _) | e
    · simp at hr
      subst hr
      obtain ⟨hn, rfl⟩ := hp
      refine ⟨hv1, pre, by simp, fun _ => ⟨hpre, fun _ => ?_, _, hw⟩⟩
      simpa using words_append hw (.done hn)
    · simp at hr
      subst hr
      obtain ⟨w, hn, harg⟩ := hp
      refine ⟨hv1, pre ++ [w], fun _ => ⟨rfl, argsRead_snoc hpre harg, by simpa using wordsFrom_snoc hw hn⟩,
        by simp⟩
    · simp at hr
      subst hr
      obtain ⟨w, hn, harg⟩ := hp
      refine ⟨hv1, pre ++ [w], by simp,
        fun _ => ⟨argsRead_snoc hpre harg, by simp, _, by simpa using wordsFrom_snoc hw hn⟩⟩

/-! ## Flags -/

theorem flag_const {k : Nat} {m : Result Std.U16} (hk : k < 16)
    (h : ∃ y : Std.I32, m = 1#u16 <<< y ∧ y.val = k) : m ⦃ z => z.val = 2 ^ k ⦄ := by
  obtain ⟨y, rfl, hy⟩ := h
  apply WP.spec_mono (U16.ShiftLeft_IScalar_spec _ y (by omega) (by omega))
  intro z hz
  have e : IScalar.toNat y = k := by simp [IScalar.toNat, hy]
  have e1 : (1#u16 : Std.U16).val = 1 := rfl
  rw [hz.1, e, e1, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hk) (by simp [U16.size, U16.numBits]))

theorem flag_authority : dir.consensus.flags.AUTHORITY ⦃ z => z.val = 2 ^ 0 ⦄ :=
  flag_const (by decide) ⟨0#i32, by unfold dir.consensus.flags.AUTHORITY; rfl, rfl⟩

theorem flag_bad_exit : dir.consensus.flags.BAD_EXIT ⦃ z => z.val = 2 ^ 1 ⦄ :=
  flag_const (by decide) ⟨1#i32, by unfold dir.consensus.flags.BAD_EXIT; rfl, rfl⟩

theorem flag_exit : dir.consensus.flags.EXIT ⦃ z => z.val = 2 ^ 2 ⦄ :=
  flag_const (by decide) ⟨2#i32, by unfold dir.consensus.flags.EXIT; rfl, rfl⟩

theorem flag_fast : dir.consensus.flags.FAST ⦃ z => z.val = 2 ^ 3 ⦄ :=
  flag_const (by decide) ⟨3#i32, by unfold dir.consensus.flags.FAST; rfl, rfl⟩

theorem flag_guard : dir.consensus.flags.GUARD ⦃ z => z.val = 2 ^ 4 ⦄ :=
  flag_const (by decide) ⟨4#i32, by unfold dir.consensus.flags.GUARD; rfl, rfl⟩

theorem flag_hsdir : dir.consensus.flags.HSDIR ⦃ z => z.val = 2 ^ 5 ⦄ :=
  flag_const (by decide) ⟨5#i32, by unfold dir.consensus.flags.HSDIR; rfl, rfl⟩

theorem flag_middle_only : dir.consensus.flags.MIDDLE_ONLY ⦃ z => z.val = 2 ^ 6 ⦄ :=
  flag_const (by decide) ⟨6#i32, by unfold dir.consensus.flags.MIDDLE_ONLY; rfl, rfl⟩

theorem flag_no_ed_consensus : dir.consensus.flags.NO_ED_CONSENSUS ⦃ z => z.val = 2 ^ 7 ⦄ :=
  flag_const (by decide) ⟨7#i32, by unfold dir.consensus.flags.NO_ED_CONSENSUS; rfl, rfl⟩

theorem flag_stable : dir.consensus.flags.STABLE ⦃ z => z.val = 2 ^ 8 ⦄ :=
  flag_const (by decide) ⟨8#i32, by unfold dir.consensus.flags.STABLE; rfl, rfl⟩

theorem flag_stale_desc : dir.consensus.flags.STALE_DESC ⦃ z => z.val = 2 ^ 9 ⦄ :=
  flag_const (by decide) ⟨9#i32, by unfold dir.consensus.flags.STALE_DESC; rfl, rfl⟩

theorem flag_running : dir.consensus.flags.RUNNING ⦃ z => z.val = 2 ^ 10 ⦄ :=
  flag_const (by decide) ⟨10#i32, by unfold dir.consensus.flags.RUNNING; rfl, rfl⟩

theorem flag_valid : dir.consensus.flags.VALID ⦃ z => z.val = 2 ^ 11 ⦄ :=
  flag_const (by decide) ⟨11#i32, by unfold dir.consensus.flags.VALID; rfl, rfl⟩

theorem flag_v2dir : dir.consensus.flags.V2DIR ⦃ z => z.val = 2 ^ 12 ⦄ :=
  flag_const (by decide) ⟨12#i32, by unfold dir.consensus.flags.V2DIR; rfl, rfl⟩

theorem nats_inj {a b : List Std.U8} : nats a = nats b ↔ a = b :=
  ⟨fun h => List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h, fun h => h ▸ rfl⟩

theorem str_eq_ok (w t : Str) :
    Str.Insts.CoreCmpPartialEqStr.eq w t = ok (decide (nats w.val = nats t.val)) := by
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, nats_inj]

theorem lit_authority : nats (toStr "Authority").val = ascii "Authority" := by decide +kernel
theorem lit_bad_exit : nats (toStr "BadExit").val = ascii "BadExit" := by decide +kernel
theorem lit_exit : nats (toStr "Exit").val = ascii "Exit" := by decide +kernel
theorem lit_fast : nats (toStr "Fast").val = ascii "Fast" := by decide +kernel
theorem lit_guard : nats (toStr "Guard").val = ascii "Guard" := by decide +kernel
theorem lit_hsdir : nats (toStr "HSDir").val = ascii "HSDir" := by decide +kernel
theorem lit_middle_only : nats (toStr "MiddleOnly").val = ascii "MiddleOnly" := by decide +kernel
theorem lit_no_ed_consensus : nats (toStr "NoEdConsensus").val = ascii "NoEdConsensus" := by decide +kernel
theorem lit_stable : nats (toStr "Stable").val = ascii "Stable" := by decide +kernel
theorem lit_stale_desc : nats (toStr "StaleDesc").val = ascii "StaleDesc" := by decide +kernel
theorem lit_running : nats (toStr "Running").val = ascii "Running" := by decide +kernel
theorem lit_valid : nats (toStr "Valid").val = ascii "Valid" := by decide +kernel
theorem lit_v2dir : nats (toStr "V2Dir").val = ascii "V2Dir" := by decide +kernel

/-- `flag_bit` is `flagBit` (dir-spec §3.4.1). -/
theorem flag_bit_spec (w : Str) :
    dir.consensus.flag_bit w ⦃ z => z.val = flagBit (nats w.val) ⦄ := by
  unfold dir.consensus.flag_bit
  simp (maxSteps := 4000000) only [str_eq_ok, bind_ok]
  simp (maxSteps := 4000000) only [lit_authority, lit_bad_exit, lit_exit, lit_fast, lit_guard,
    lit_hsdir, lit_middle_only, lit_no_ed_consensus, lit_stable, lit_stale_desc, lit_running,
    lit_valid, lit_v2dir, decide_eq_true_eq]
  unfold flagBit
  by_cases h0 : nats w.val = ascii "Authority"
  · simp only [h0, ite_true]
    exact WP.spec_mono flag_authority (fun z hz => by rw [hz]; rfl)
  simp only [h0, ite_false]
  by_cases h1 : nats w.val = ascii "BadExit"
  · simp only [h1, ite_true]
    exact WP.spec_mono flag_bad_exit (fun z hz => by rw [hz]; rfl)
  simp only [h1, ite_false]
  by_cases h2 : nats w.val = ascii "Exit"
  · simp only [h2, ite_true]
    exact WP.spec_mono flag_exit (fun z hz => by rw [hz]; rfl)
  simp only [h2, ite_false]
  by_cases h3 : nats w.val = ascii "Fast"
  · simp only [h3, ite_true]
    exact WP.spec_mono flag_fast (fun z hz => by rw [hz]; rfl)
  simp only [h3, ite_false]
  by_cases h4 : nats w.val = ascii "Guard"
  · simp only [h4, ite_true]
    exact WP.spec_mono flag_guard (fun z hz => by rw [hz]; rfl)
  simp only [h4, ite_false]
  by_cases h5 : nats w.val = ascii "HSDir"
  · simp only [h5, ite_true]
    exact WP.spec_mono flag_hsdir (fun z hz => by rw [hz]; rfl)
  simp only [h5, ite_false]
  by_cases h6 : nats w.val = ascii "MiddleOnly"
  · simp only [h6, ite_true]
    exact WP.spec_mono flag_middle_only (fun z hz => by rw [hz]; rfl)
  simp only [h6, ite_false]
  by_cases h7 : nats w.val = ascii "NoEdConsensus"
  · simp only [h7, ite_true]
    exact WP.spec_mono flag_no_ed_consensus (fun z hz => by rw [hz]; rfl)
  simp only [h7, ite_false]
  by_cases h8 : nats w.val = ascii "Stable"
  · simp only [h8, ite_true]
    exact WP.spec_mono flag_stable (fun z hz => by rw [hz]; rfl)
  simp only [h8, ite_false]
  by_cases h9 : nats w.val = ascii "StaleDesc"
  · simp only [h9, ite_true]
    exact WP.spec_mono flag_stale_desc (fun z hz => by rw [hz]; rfl)
  simp only [h9, ite_false]
  by_cases h10 : nats w.val = ascii "Running"
  · simp only [h10, ite_true]
    exact WP.spec_mono flag_running (fun z hz => by rw [hz]; rfl)
  simp only [h10, ite_false]
  by_cases h11 : nats w.val = ascii "Valid"
  · simp only [h11, ite_true]
    exact WP.spec_mono flag_valid (fun z hz => by rw [hz]; rfl)
  simp only [h11, ite_false]
  by_cases h12 : nats w.val = ascii "V2Dir"
  · simp only [h12, ite_true]
    exact WP.spec_mono flag_v2dir (fun z hz => by rw [hz]; rfl)
  simp only [h12, ite_false]
  simp

theorem bytesCmp_lt (a b : List Std.U8) :
    anon_rpc_tor.bytesCmp a b = .lt ↔ lexLt (nats a) (nats b) = true := by
  induction a generalizing b with
  | nil => cases b <;> simp [anon_rpc_tor.bytesCmp, lexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [anon_rpc_tor.bytesCmp, lexLt]
    | cons y ys =>
      simp only [anon_rpc_tor.bytesCmp, nats, List.map_cons, lexLt]
      by_cases h1 : x.val < y.val
      · simp [h1]
      · by_cases h2 : y.val < x.val
        · simp [h1, h2]
        · simp only [h1, h2, ite_false]; exact ih ys

/-- One flag of an `s` line (`Flags::argument`): a flag that does not come after the one before
it is refused, then a flag past `FLAGS_MAX`; otherwise its bit joins the set. -/
theorem flags_argument_ok (st : dir.consensus.Flags) (w : Str)
    (x : core.result.Result Unit dir.ParseError × dir.consensus.Flags)
    (hx : dir.consensus.Flags.Insts.Anon_rpc_torDirArgsArguments.argument st w = ok x) :
    (match st.previous with
      | none => true
      | some p => lexLt (nats p.val) (nats w.val)) = false ∧ x = (.Err (.InvalidArgument st.field), st) ∨
    (match st.previous with
      | none => true
      | some p => lexLt (nats p.val) (nats w.val)) = true ∧
      (flagsMax < st.count.val + 1 ∧ x.1 = .Err (.TooMany st.field) ∨
       st.count.val + 1 ≤ flagsMax ∧ x.1 = .Ok () ∧
        x.2.bits.val = st.bits.val ||| flagBit (nats w.val) ∧ x.2.previous = some w ∧
        x.2.count.val = st.count.val + 1 ∧ x.2.field = st.field) := by
  have tail : ∀ x, (do
      let i ← st.count + 1#usize
      if i > dir.FLAGS_MAX then
        ok (core.result.Result.Err (dir.ParseError.TooMany st.field), { st with count := i })
      else
        let i1 ← dir.consensus.flag_bit w
        let i2 ← lift (st.bits ||| i1)
        ok (core.result.Result.Ok (), { st with bits := i2, previous := (some w), count := i })) = ok x →
      (flagsMax < st.count.val + 1 ∧ x.1 = .Err (.TooMany st.field) ∨
       st.count.val + 1 ≤ flagsMax ∧ x.1 = .Ok () ∧
        x.2.bits.val = st.bits.val ||| flagBit (nats w.val) ∧ x.2.previous = some w ∧
        x.2.count.val = st.count.val + 1 ∧ x.2.field = st.field) := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := bind_eq_ok hx
    have hiv : i.val = st.count.val + 1 := by
      have h := UScalar.add_equiv st.count 1#usize
      rw [hi] at h; simpa using h.2.1
    have hmax : dir.FLAGS_MAX.val = flagsMax := by unfold dir.FLAGS_MAX flagsMax; rfl
    by_cases hgt : i > dir.FLAGS_MAX
    · rw [if_pos hgt] at hx
      simp at hx; subst hx
      left
      refine ⟨?_, rfl⟩
      have : dir.FLAGS_MAX.val < i.val := hgt
      omega
    · rw [if_neg hgt] at hx
      obtain ⟨u, hu, hx⟩ := bind_eq_ok hx
      obtain ⟨u', hu', hub⟩ := spec_ok_exists (flag_bit_spec w)
      rw [hu] at hu'; simp at hu'; subst hu'
      simp [lift] at hx; subst hx
      right
      have : ¬ dir.FLAGS_MAX.val < i.val := hgt
      refine ⟨by omega, rfl, ?_, rfl, hiv, rfl⟩
      rw [UScalar.val_or, hub]
  unfold dir.consensus.Flags.Insts.Anon_rpc_torDirArgsArguments.argument at hx
  split at hx
  · rename_i hp
    right
    rw [hp]
    exact ⟨rfl, tail x hx⟩
  · rename_i p hp
    rw [hp]
    simp only [Str.Insts.CoreCmpOrd.cmp, bind_ok, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering,
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq] at hx
    by_cases hlt : lexLt (nats p.val) (nats w.val) = true
    · have hc := (bytesCmp_lt p.val w.val).mpr hlt
      simp only [hc, decide_true, bind_ok, bind_tc_ok, Bool.not_true, Bool.false_eq_true, ite_false,
        decide_not, not_true_eq_false, decide_false] at hx
      right
      exact ⟨hlt, tail x hx⟩
    · have hc : anon_rpc_tor.bytesCmp p.val w.val ≠ .lt := fun e => hlt ((bytesCmp_lt _ _).mp e)
      simp only [hc, decide_false, bind_ok, bind_tc_ok, Bool.not_false, ite_true, decide_not,
        not_false_eq_true, decide_true] at hx
      simp at hx; subst hx
      left
      simpa using hlt

/-! ## The flag set -/

theorem asc_prefix : ∀ (a b : List (List Nat)), ascending (a ++ b) = true → ascending a = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: y :: t, b, h => by
    simp only [List.cons_append, ascending, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, asc_prefix (y :: t) b h.2⟩

theorem asc_snoc : ∀ (pre : List (List Nat)) (w : List Nat), ascending pre = true →
    ascending (pre ++ [w]) = (match pre.getLast? with
      | none => true
      | some p => lexLt p w)
  | [], _, _ => rfl
  | [x], w, _ => by simp [ascending]
  | x :: y :: t, w, h => by
    simp only [ascending, Bool.and_eq_true] at h
    have := asc_snoc (y :: t) w h.2
    simp only [List.cons_append, ascending, h.1, Bool.true_and]
    rw [List.cons_append] at this
    rw [this]
    simp [List.getLast?_cons_cons]

/-- What the `Flags` callback holds after the flags `pre`: their set, the last of them, their
count, and that they are in order and within `flagsMax`. -/
def FlagsAt (implicit : Nat) (field : Str) (pre : List (List Nat)) (st : dir.consensus.Flags) : Prop :=
  st.bits.val = flagsOf implicit pre ∧ st.previous.map (fun p => nats p.val) = pre.getLast? ∧
  st.count.val = pre.length ∧ st.field = field ∧ ascending pre = true ∧ pre.length ≤ flagsMax

theorem take_snoc_append (pre rest : List (List Nat)) (w : List Nat) (h : pre.length ≤ flagsMax) :
    ∃ t, (pre ++ w :: rest).take (flagsMax + 1) = pre ++ [w] ++ t ∧ t.length = min (flagsMax - pre.length) rest.length := by
  refine ⟨rest.take (flagsMax - pre.length), ?_, by simp⟩
  rw [List.take_append]
  have : flagsMax + 1 - pre.length = (flagsMax - pre.length) + 1 := by omega
  rw [this, List.take_succ_cons, List.take_of_length_le (by omega)]
  simp

theorem prev_match {st : dir.consensus.Flags} {pre : List (List Nat)} (w : List Nat)
    (hprev : st.previous.map (fun p => nats p.val) = pre.getLast?) :
    (match st.previous with
      | none => true
      | some p => lexLt (nats p.val) w) =
    (match pre.getLast? with
      | none => true
      | some p => lexLt p w) := by
  rw [← hprev]; cases st.previous <;> rfl

theorem refusal_unordered {pre rest : List (List Nat)} {w : List Nat} (hlen : pre.length ≤ flagsMax)
    (hord : ascending (pre ++ [w]) = false) : flagsRefusal (pre ++ w :: rest) = some .unordered := by
  obtain ⟨t, ht, -⟩ := take_snoc_append pre rest w hlen
  unfold flagsRefusal
  rw [ht]
  have : ascending (pre ++ [w] ++ t) = false := by
    cases hh : ascending (pre ++ [w] ++ t)
    · rfl
    · rw [asc_prefix _ _ hh] at hord; cases hord
  rw [this]; rfl

theorem refusal_too_many {pre rest : List (List Nat)} {w : List Nat} (hlen : pre.length = flagsMax)
    (hord : ascending (pre ++ [w]) = true) : flagsRefusal (pre ++ w :: rest) = some .tooMany := by
  obtain ⟨t, ht, htl⟩ := take_snoc_append pre rest w (by omega)
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ht0
  unfold flagsRefusal
  rw [ht, List.append_nil, hord]
  have : flagsMax < (pre ++ w :: rest).length := by simp; omega
  simp only [Bool.true_eq_false, ite_false, this, ite_true]

theorem flags_read (implicit : Nat) (field : Str) {st st' : dir.consensus.Flags} {ws : List Str}
    {o : core.result.Result Unit dir.ParseError}
    (h : ArgsRead dir.consensus.Flags.Insts.Anon_rpc_torDirArgsArguments st ws st' o) :
    ∀ pre, FlagsAt implicit field pre st →
      (o = .Ok () → FlagsAt implicit field (pre ++ ws.map (fun w => nats w.val)) st') ∧
      (∀ e, o = .Err e → ∀ rest,
        (e = .InvalidArgument field ∧
          flagsRefusal (pre ++ ws.map (fun w => nats w.val) ++ rest) = some .unordered) ∨
        (e = .TooMany field ∧
          flagsRefusal (pre ++ ws.map (fun w => nats w.val) ++ rest) = some .tooMany)) := by
  induction h with
  | done a => intro pre hp; exact ⟨fun _ => (by simpa using hp), fun e he => (by cases he)⟩
  | @refuse a a' w e hw =>
    intro pre ⟨hb, hprev, hc, hf, hasc, hlen⟩
    refine ⟨fun h => (by cases h), fun e' he rest => ?_⟩
    cases he
    have hsn := asc_snoc pre (nats w.val) hasc
    rw [← prev_match (nats w.val) hprev] at hsn
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
    rcases flags_argument_ok a w _ hw with ⟨hord, hx⟩ | ⟨hord, ⟨hgt, hx⟩ | ⟨-, hx, -⟩⟩
    · rw [Prod.mk.injEq] at hx
      obtain ⟨hx1, rfl⟩ := hx
      cases hx1
      left
      rw [hord] at hsn
      exact ⟨hf ▸ rfl, refusal_unordered hlen hsn⟩
    · cases hx
      right
      rw [hord] at hsn
      exact ⟨hf ▸ rfl, refusal_too_many (by omega) hsn⟩
    · cases hx
  | @cons a a1 a' w ws o hw _ ih =>
    intro pre ⟨hb, hprev, hc, hf, hasc, hlen⟩
    have hsn := asc_snoc pre (nats w.val) hasc
    rw [← prev_match (nats w.val) hprev] at hsn
    rcases flags_argument_ok a w _ hw with ⟨-, hx⟩ | ⟨hord, ⟨-, hx⟩ | ⟨hle, -, hb1, hp1, hc1, hf1⟩⟩
    · rw [Prod.mk.injEq] at hx; cases hx.1
    · cases hx
    · rw [hord] at hsn
      have hat : FlagsAt implicit field (pre ++ [nats w.val]) a1 := by
        refine ⟨?_, ?_, ?_, ?_, hsn, ?_⟩
        · rw [hb1, hb]; simp [flagsOf, List.foldl_append]
        · rw [hp1]; simp
        · rw [hc1, hc]; simp
        · rw [hf1, hf]
        · simp; omega
      have := ih (pre ++ [nats w.val]) hat
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using this

theorem words_unique {l : List Nat} {ws vs : List (List Nat)} (h : Words l ws) (h' : Words l vs) :
    ws = vs := by
  induction h generalizing vs with
  | done hn => cases h' with
    | done _ => rfl
    | step hn' _ => rw [hn] at hn'; cases hn'
  | step hn _ ih => cases h' with
    | done hn' => rw [hn] at hn'; cases hn'
    | step hn' hr =>
      rw [hn] at hn'
      simp only [Prod.mk.injEq, Option.some.injEq] at hn'
      obtain ⟨rfl, rfl⟩ := hn'
      rw [ih hr]

theorem refusal_none {ws : List (List Nat)} (ha : ascending ws = true) (hl : ws.length ≤ flagsMax) :
    flagsRefusal ws = none := by
  unfold flagsRefusal
  rw [List.take_of_length_le (by omega), ha]
  simp only [Bool.true_eq_false, ite_false]
  rw [if_neg (by omega)]

/-- The `s` line's flags (dir-spec §3.4.1, §1.2). `flag_bits` that returns read the arguments
of `values` as the words `ws`: in lexical order and at most `flagsMax` of them, it gives
`implicit` joined with their bits; otherwise it refuses the line, naming `field`. The words are
the arguments' own (`words_unique`). -/
theorem flag_bits_spec (values : dir.lex.Args) (implicit : Std.U16) (field : Str)
    (ha : asciiBounded (nats values.rest.val)) :
    OkSpec (dir.consensus.flag_bits values implicit field) (fun x =>
      ∃ ws, Words (nats values.rest.val) ws ∧
        match flagsRefusal ws with
        | none => ∃ b : Std.U16, x.1 = .Ok b ∧ b.val = flagsOf implicit.val ws
        | some .unordered => x.1 = .Err (.InvalidArgument field)
        | some .tooMany => x.1 = .Err (.TooMany field)) := by
  refine (okSpec_iff _ _).mpr ?_
  intro x hx
  unfold dir.consensus.flag_bits at hx
  obtain ⟨⟨r, v1, fl⟩, h1, hx⟩ := bind_eq_ok hx
  obtain ⟨ws, hread, hall, m, hfrom⟩ := okSpec_of_eq (each_arg_spec _ values _ ha) h1
  have h0 : FlagsAt implicit.val field [] { bits := implicit, previous := none, count := 0#usize, field } :=
    ⟨by simp [flagsOf], rfl, rfl, rfl, rfl, by simp [flagsMax]⟩
  obtain ⟨hok, herr⟩ := flags_read implicit.val field hread [] h0
  simp only [List.nil_append] at hok herr
  obtain ⟨cf, h2, hx⟩ := bind_eq_ok hx
  cases r with
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at h2
    subst h2
    simp at hx; subst hx
    obtain ⟨hb, -, -, -, hasc, hlen⟩ := hok rfl
    refine ⟨_, hall rfl, ?_⟩
    rw [refusal_none hasc hlen]
    exact ⟨_, rfl, hb⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at h2
    subst h2
    obtain ⟨r1, h4, hx⟩ := bind_eq_ok hx
    obtain ⟨e', he, rfl⟩ := (from_residual_same _ _).mp h4
    cases he
    simp at hx; subst hx
    obtain ⟨rest, hrest⟩ := words_exist m
    refine ⟨_, words_append hfrom hrest, ?_⟩
    rcases herr e rfl rest with ⟨rfl, hu⟩ | ⟨rfl, ht⟩
    · rw [hu]
    · rw [ht]

example : flagsRefusal [ascii "Fast", ascii "Running"] = none := by decide

/-- A text of octets below 0x80 meets `asciiBounded`. -/
theorem asciiBounded_of_ascii {t : List Nat} (h : ∀ x ∈ t, x < 0x80) : asciiBounded t := by
  intro i hi _ hc
  have hm : t[i + 1]! ∈ t := by
    rw [getElem!_pos t (i + 1) hi]; exact List.getElem_mem hi
  have := h _ hm
  omega

/-- `flag_bits_spec`'s premise holds of an `s` line's arguments. -/
example : asciiBounded (ascii " Fast Running") := asciiBounded_of_ascii (by decide)

end AnonRpcTor.Proofs.Dir
