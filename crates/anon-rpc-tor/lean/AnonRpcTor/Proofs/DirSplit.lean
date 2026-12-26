/-
`args::split` (`src/dir/args.rs`) against `Spec.Netdoc.pieces`: on an ASCII-bounded text it hands
its `Pieces` reader the pieces between the separator octets, in order, and stops at the first
refusal, as `foldPieces` reads them. Partial correctness (`OkSpec`), as for the rest of the lexer.
-/
import AnonRpcTor.Proofs.DirRelay
import AnonRpcTor.Spec.DirSplit

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false

theorem post_of_eq {α : Type} {m : Result α} {P : α → Prop} {z : α} (hs : WP.spec m P)
    (h : m = ok z) : P z := by
  obtain ⟨a, ha, hp⟩ := spec_ok_exists hs
  rw [h] at ha; simp at ha; subst ha; exact hp


/-! ## `byte_from` -/

theorem opt_ne8 (a b : Option Std.U8) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU8) a b =
      ok (decide ¬ (a = b)) := by
  have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 a b =
      ok (decide (a = b)) := by
    cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.PartialEqU8]
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption, heq, bind_tc_ok]
  by_cases h : a = b <;> simp [h]

/-- `byte_from` returns the first index from `from` that holds `b`, or the length. -/
theorem byte_from_ok (bytes : Slice Std.U8) (fr : Std.Usize) (b : Std.U8)
    (hf : fr.val ≤ bytes.val.length) (r : Std.Usize) (h : dir.args.byte_from bytes fr b = ok r) :
    fr.val ≤ r.val ∧ r.val ≤ bytes.val.length ∧
      (∀ k, fr.val ≤ k → k < r.val → bytes.val[k]? ≠ some b) ∧
      (r.val < bytes.val.length → bytes.val[r.val]? = some b) := by
  unfold dir.args.byte_from dir.args.byte_from_loop at h
  refine loop_partial
    (fun (i : Std.Usize) => fr.val ≤ i.val ∧ i.val ≤ bytes.val.length ∧
      ∀ k, fr.val ≤ k → k < i.val → bytes.val[k]? ≠ some b)
    (fun (i : Std.Usize) => fr.val ≤ i.val ∧ i.val ≤ bytes.val.length ∧
      (∀ k, fr.val ≤ k → k < i.val → bytes.val[k]? ≠ some b) ∧
      (i.val < bytes.val.length → bytes.val[i.val]? = some b))
    _ ?_ _ ⟨le_refl _, hf, fun k h1 h2 => by omega⟩ _ h
  rintro i ⟨h1, h2, h3⟩ x hx
  unfold dir.args.byte_from_loop.body at hx
  by_cases hlt : i < Slice.len bytes
  · rw [if_pos hlt, byte_at_eq, bind_ok, opt_ne8, bind_ok] at hx
    have hlt' : i.val < bytes.val.length := by simpa [Slice.len_val] using hlt
    by_cases hb : bytes.val[i.val]? = some b
    · simp only [hb, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
        ok.injEq] at hx
      subst hx
      exact ⟨h1, h2, h3, fun _ => hb⟩
    · simp only [hb, not_false_eq_true, decide_true, ite_true] at hx
      obtain ⟨i1, hi1, hx⟩ := bind_eq_ok hx
      have hv : i1.val = i.val + 1 := by
        have := post_of_eq (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) hi1; simpa using this
      simp only [ok.injEq] at hx; subst hx
      refine ⟨by omega, by omega, fun k hk1 hk2 => ?_⟩
      by_cases hk : k = i.val
      · rw [hk]; exact hb
      · exact h3 k hk1 (by omega)
  · rw [if_neg hlt] at hx
    simp only [ok.injEq] at hx; subst hx
    have : bytes.val.length ≤ i.val := by
      have := hlt; simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at this; omega
    exact ⟨h1, h2, h3, fun h => by omega⟩


theorem nats_getElem? (l : List Std.U8) (k : Nat) : (nats l)[k]? = (l[k]?).map (·.val) := by
  simp [nats]

theorem takeWhile_len_of_index (l : List Nat) (c e : Nat) (he : e ≤ l.length)
    (hne : ∀ k, k < e → l[k]? ≠ some c) (heq : e < l.length → l[e]? = some c) :
    (l.takeWhile (· != c)).length = e := by
  induction l generalizing e with
  | nil => simp at he; simp [he]
  | cons x l ih =>
    cases e with
    | zero =>
      have := heq (by simp); simp at this; simp [this]
    | succ e =>
      have hx : x ≠ c := fun h => hne 0 (by omega) (by simp [h])
      have hxc : (x != c) = true := by simpa using hx
      rw [List.takeWhile_cons]
      simp only [hxc, ite_true, List.length_cons]
      congr 1
      exact ih e (by simpa using he) (fun k hk => by simpa using hne (k + 1) (by omega))
        (fun h => by simpa using heq (by simpa using h))

theorem bnd_ascii (s : Str) (n : Nat) (b : Std.U8) (hb : s.val[n]? = some b) (h80 : b.val < 0x80) :
    isCharBoundary s n = true := by
  simp [isCharBoundary, hb, h80]

theorem bnd_len (s : Str) : isCharBoundary s s.val.length = true := by
  simp [isCharBoundary, Slice.length]

theorem bnd_zero (s : Str) : isCharBoundary s 0 = true := by
  simp [isCharBoundary]

theorem nats_ne (l : List Std.U8) (k : Nat) (c : Std.U8) (h : l[k]? ≠ some c) :
    (nats l)[k]? ≠ some c.val := by
  rw [nats_getElem?]
  cases hk : l[k]? with
  | none => simp
  | some y =>
    simp only [Option.map_some, ne_eq, Option.some.injEq]
    intro hy; apply h; rw [hk, UScalar.eq_of_val_eq hy]

theorem nats_eq (l : List Std.U8) (k : Nat) (c : Std.U8) (h : l[k]? = some c) :
    (nats l)[k]? = some c.val := by
  rw [nats_getElem?, h]; rfl

theorem take_length_takeWhile {α : Type} (p : α → Bool) :
    ∀ l : List α, l.take (l.takeWhile p).length = l.takeWhile p
  | [] => rfl
  | x :: l => by
    rw [List.takeWhile_cons]
    by_cases hx : p x = true
    · simp only [hx, ite_true, List.length_cons, List.take_succ_cons, take_length_takeWhile p l]
    · simp [hx]


/-- The text from `st` is the piece up to `en`, then the separator `c` and the rest, or nothing. -/
theorem drop_piece (L : List Nat) (c st en : Nat) (hse : st ≤ en) (hel : en ≤ L.length)
    (hne : ∀ k, st ≤ k → k < en → L[k]? ≠ some c) (heq : en < L.length → L[en]? = some c) :
    (∀ x ∈ (L.drop st).take (en - st), x ≠ c) ∧
    L.drop st = (L.drop st).take (en - st) ++
      (if en < L.length then c :: L.drop (en + 1) else []) := by
  constructor
  · intro x hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
    have hk' : k < en - st := by simp at hk; omega
    have : L[st + k]? = some x := by
      rw [← hkx]; simp [List.getElem?_eq_getElem (by simp at hk; omega)]
    intro h32; subst h32
    exact hne (st + k) (by omega) (by omega) this
  · conv_lhs => rw [← List.take_append_drop (en - st) (L.drop st)]
    congr 1
    rw [List.drop_drop, show st + (en - st) = en by omega]
    by_cases hl : en < L.length
    · rw [if_pos hl, List.drop_eq_getElem_cons hl]
      have := heq hl
      rw [List.getElem?_eq_getElem hl] at this
      simp only [Option.some.injEq] at this
      rw [this]
    · rw [if_neg hl, List.drop_of_length_le (by omega)]


/-! ## The pieces of a text -/

/-- A piece of the reading: left out when empty under `skip`, else the piece itself. -/
def keep (skip : Bool) (p : List Nat) : List (List Nat) :=
  if skip = true ∧ p = [] then [] else [p]

theorem splitGo_append (sep : Nat) (cur : List Nat) : ∀ (p r : List Nat), (∀ x ∈ p, x ≠ sep) →
    splitGo sep cur (p ++ r) = splitGo sep (cur ++ p) r
  | [], r, _ => by simp
  | c :: p, r, hp => by
    have hc : c ≠ sep := hp c (by simp)
    rw [List.cons_append, splitGo, if_neg hc,
      splitGo_append sep (cur ++ [c]) p r (fun x hx => hp x (by simp [hx]))]
    simp

theorem splitAllGo_append (sep : Nat) (cur : List Nat) : ∀ (p r : List Nat), (∀ x ∈ p, x ≠ sep) →
    splitAllGo sep cur (p ++ r) = splitAllGo sep (cur ++ p) r
  | [], r, _ => by simp
  | c :: p, r, hp => by
    have hc : c ≠ sep := hp c (by simp)
    rw [List.cons_append, splitAllGo, if_neg hc,
      splitAllGo_append sep (cur ++ [c]) p r (fun x hx => hp x (by simp [hx]))]
    simp

theorem pieces_last (sep : Nat) (skip : Bool) {p : List Nat} (hp : ∀ x ∈ p, x ≠ sep) :
    pieces sep skip p = keep skip p := by
  unfold pieces keep
  cases skip
  · have := splitAllGo_append sep [] p [] hp
    rw [List.append_nil] at this
    simp only [Bool.false_eq_true, ite_false, false_and]
    rw [this]; simp [splitAllGo]
  · have := splitGo_append sep [] p [] hp
    rw [List.append_nil] at this
    simp only [ite_true, true_and]
    rw [this]; simp [splitGo]

theorem pieces_cons (sep : Nat) (skip : Bool) {p : List Nat} (r : List Nat) (hp : ∀ x ∈ p, x ≠ sep) :
    pieces sep skip (p ++ sep :: r) = keep skip p ++ pieces sep skip r := by
  unfold pieces keep
  cases skip
  · simp only [Bool.false_eq_true, ite_false, false_and]
    rw [splitAllGo_append sep [] p _ hp]
    simp [splitAllGo]
  · simp only [ite_true, true_and]
    rw [splitGo_append sep [] p _ hp]
    simp [splitGo]

theorem foldPieces_append {σ ε : Type} (f : σ → List Nat → Except ε σ) (s : σ) (p : List Nat)
    (ps : List (List Nat)) : foldPieces f s ([p] ++ ps) =
      match f s p with
      | .ok s' => foldPieces f s' ps
      | .error e => .error e := rfl

/-! ## One step of `split` -/

/-- What a `Pieces` reader does with one piece, as the fold `f` reads it: `Rep` relates the
fold's state to the reader's, `ErrRep` the fold's refusals to the reader's errors. -/
def PieceSpec {P E σ ε : Type} (PI : dir.args.Pieces P E) (text : Str)
    (f : σ → List Nat → Except ε σ) (Rep : σ → P → Prop) (ErrRep : ε → E → Prop) : Prop :=
  ∀ (s : σ) (p : P) (st en : Std.Usize), Rep s p → st.val ≤ en.val → en.val ≤ text.val.length →
    isCharBoundary text st.val = true → isCharBoundary text en.val = true →
    ∀ x, PI.piece p text st en = ok x →
      match x.1 with
      | .Ok () => ∃ s', f s (((nats text.val).drop st.val).take (en.val - st.val)) = .ok s' ∧
          Rep s' x.2
      | .Err e => ∃ er, f s (((nats text.val).drop st.val).take (en.val - st.val)) = .error er ∧
          ErrRep er e

/-- What a step of `split` returns from `st`, against the pieces of the rest. -/
def StepPost {P E σ ε : Type} (text : Str) (sep : Nat) (skip : Bool)
    (f : σ → List Nat → Except ε σ) (Rep : σ → P → Prop) (ErrRep : ε → E → Prop) (s : σ)
    (st : Nat) (x : core.result.Result (Option Std.Usize) E × P) : Prop :=
  match x.1 with
  | .Ok none => ∃ s', foldPieces f s (pieces sep skip ((nats text.val).drop st)) = .ok s' ∧ Rep s' x.2
  | .Ok (some nx) => nx.val ≤ text.val.length ∧ isCharBoundary text nx.val = true ∧
      ∃ s', foldPieces f s (pieces sep skip ((nats text.val).drop st)) =
        foldPieces f s' (pieces sep skip ((nats text.val).drop nx.val)) ∧ Rep s' x.2
  | .Err e => ∃ er, foldPieces f s (pieces sep skip ((nats text.val).drop st)) = .error er ∧
      ErrRep er e

theorem len_bind (text : Str) {β : Type} (g : Std.Usize → Result β) :
    (do let i ← core.str.Str.len text; g i) = g (Slice.len text) := by
  simp only [core.str.Str.len, bind_ok]

/-- The end of a step: past the separator, or the end of the text. -/
theorem step_end {P E σ ε : Type} (text : Str) (ha : asciiBounded (nats text.val)) (sep : Std.U8)
    (hsep : sep.val < 0x80) (skip : Bool) (f : σ → List Nat → Except ε σ)
    (Rep : σ → P → Prop) (ErrRep : ε → E → Prop) (s s' : σ) (st en : Std.Usize) (p : P)
    (hen : en.val ≤ text.val.length) (hat : en.val < text.val.length → text.val[en.val]? = some sep)
    (hrd : en.val < text.val.length → foldPieces f s (pieces sep.val skip ((nats text.val).drop st.val)) =
      foldPieces f s' (pieces sep.val skip ((nats text.val).drop (en.val + 1))))
    (hfin : ¬ en.val < text.val.length →
      foldPieces f s (pieces sep.val skip ((nats text.val).drop st.val)) = .ok s')
    (hr : Rep s' p) (x : core.result.Result (Option Std.Usize) E × P)
    (h : (if en ≥ Slice.len text then ok (core.result.Result.Ok none, p) else do
        let i1 ← en + 1#usize
        ok (core.result.Result.Ok (some i1), p)) = ok x) :
    StepPost text sep.val skip f Rep ErrRep s st.val x := by
  have hlen : (Slice.len text).val = text.val.length := by simp [Slice.len_val, Slice.length]
  by_cases hge : en ≥ Slice.len text
  · rw [if_pos hge] at h
    simp only [ok.injEq] at h; subst h
    have hge' : ¬ en.val < text.val.length := by
      have := hge; simp only [ge_iff_le, UScalar.le_equiv] at this; omega
    exact ⟨s', hfin hge', hr⟩
  · rw [if_neg hge] at h
    have hlt : en.val < text.val.length := by
      have := hge; simp only [ge_iff_le, UScalar.le_equiv, not_le] at this; omega
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v : i1.val = en.val + 1 := by
      have := post_of_eq (Usize.add_spec (x := en) (y := 1#usize) (by scalar_tac)) hi1
      simpa using this
    simp only [ok.injEq] at h; subst h
    refine ⟨by omega, ?_, s', by rw [hi1v]; exact hrd hlt, hr⟩
    rw [hi1v]; exact bnd_after text ha en.val sep (hat hlt) hsep

/-- The step that reads the piece `st..en`. -/
theorem step_piece {P E σ ε : Type} (PI : dir.args.Pieces P E) (text : Str)
    (ha : asciiBounded (nats text.val)) (sep : Std.U8) (hsep : sep.val < 0x80) (skip : Bool)
    (f : σ → List Nat → Except ε σ) (Rep : σ → P → Prop) (ErrRep : ε → E → Prop)
    (hpc : PieceSpec PI text f Rep ErrRep) (s : σ) (p : P) (hr : Rep s p) (st en : Std.Usize)
    (hse : st.val ≤ en.val) (hen : en.val ≤ text.val.length)
    (hb : isCharBoundary text st.val = true) (hbe : isCharBoundary text en.val = true)
    (hat : en.val < text.val.length → text.val[en.val]? = some sep)
    (hsp : pieces sep.val skip ((nats text.val).drop st.val) =
      [((nats text.val).drop st.val).take (en.val - st.val)] ++
        (if en.val < text.val.length then pieces sep.val skip ((nats text.val).drop (en.val + 1))
          else []))
    (x : core.result.Result (Option Std.Usize) E × P)
    (h : (do
      let (r, pieces1) ← PI.piece p text st en
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i ← core.str.Str.len text
        if en >= i
        then ok (core.result.Result.Ok none, pieces1)
        else
          let i1 ← en + 1#usize
          ok (core.result.Result.Ok (some i1), pieces1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option Std.Usize) (core.convert.FromSame E) residual
        ok (r1, pieces1)) = ok x) :
    StepPost text sep.val skip f Rep ErrRep s st.val x := by
  obtain ⟨⟨r, p1⟩, hpi, h⟩ := bind_eq_ok h
  have hpo := hpc s p st en hr hse hen hb hbe _ hpi
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only [len_bind] at h
    obtain ⟨s', hf, hrep⟩ := hpo
    refine step_end text ha sep hsep skip f Rep ErrRep s s' st en p1 hen hat ?_ ?_ hrep x h
    · intro hl
      rw [hsp, if_pos hl, foldPieces_append, hf]
    · intro hl
      rw [hsp, if_neg hl, foldPieces_append, hf]; rfl
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only at h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    obtain ⟨e', he', rfl⟩ := (from_residual_same _ _).mp hr1
    cases he'
    simp only [ok.injEq] at h; subst h
    obtain ⟨er, hf, hre⟩ := hpo
    exact ⟨er, by rw [hsp, foldPieces_append, hf], hre⟩

/-- One step of `split` from `st`: it reads the piece up to the next separator, or the end, and
says where the next piece starts. -/
theorem split_step_spec {P E σ ε : Type} (PI : dir.args.Pieces P E) (text : Str)
    (ha : asciiBounded (nats text.val)) (sep : Std.U8) (hsep : sep.val < 0x80) (skip : Bool)
    (f : σ → List Nat → Except ε σ) (Rep : σ → P → Prop) (ErrRep : ε → E → Prop)
    (hpc : PieceSpec PI text f Rep ErrRep) (s : σ) (p : P) (hr : Rep s p) (st : Std.Usize)
    (hst : st.val ≤ text.val.length) (hb : isCharBoundary text st.val = true)
    (x : core.result.Result (Option Std.Usize) E × P)
    (h : dir.args.split_step PI text st sep skip p = ok x) :
    StepPost text sep.val skip f Rep ErrRep s st.val x := by
  unfold dir.args.split_step at h
  rw [as_bytes_bind] at h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  obtain ⟨h1, h2, h3, h4⟩ := byte_from_ok text st sep hst en hen
  have hLl : (nats text.val).length = text.val.length := by simp [nats]
  have hne : ∀ k, st.val ≤ k → k < en.val → (nats text.val)[k]? ≠ some sep.val :=
    fun k a b => nats_ne _ _ _ (h3 k a b)
  have heq : en.val < (nats text.val).length → (nats text.val)[en.val]? = some sep.val :=
    fun hl => nats_eq _ _ _ (h4 (by omega))
  obtain ⟨hpc32, hdrop⟩ := drop_piece (nats text.val) sep.val st.val en.val h1 (by omega) hne heq
  have hpcl : (((nats text.val).drop st.val).take (en.val - st.val)).length = en.val - st.val := by
    simp; omega
  have hsp : pieces sep.val skip ((nats text.val).drop st.val) =
      keep skip (((nats text.val).drop st.val).take (en.val - st.val)) ++
        (if en.val < text.val.length then pieces sep.val skip ((nats text.val).drop (en.val + 1))
          else []) := by
    conv_lhs => rw [hdrop]
    by_cases hl : en.val < text.val.length
    · rw [if_pos (by omega), pieces_cons _ _ _ hpc32, if_pos hl]
    · rw [if_neg (by omega), List.append_nil, pieces_last _ _ hpc32, if_neg hl, List.append_nil]
  have hbe : isCharBoundary text en.val = true := by
    by_cases hl : en.val < text.val.length
    · exact bnd_ascii text _ sep (h4 hl) hsep
    · have : en.val = text.val.length := by omega
      rw [this]; exact bnd_len text
  cases skip with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    have hk : keep false (((nats text.val).drop st.val).take (en.val - st.val)) =
        [((nats text.val).drop st.val).take (en.val - st.val)] := by simp [keep]
    rw [hk] at hsp
    exact step_piece PI text ha sep hsep false f Rep ErrRep hpc s p hr st en h1 h2 hb hbe h4 hsp x h
  | true =>
    simp only [ite_true] at h
    by_cases hgt : en > st
    · rw [if_pos hgt] at h
      have hgt' : st.val < en.val := by simpa [UScalar.lt_equiv] using hgt
      have hk : keep true (((nats text.val).drop st.val).take (en.val - st.val)) =
          [((nats text.val).drop st.val).take (en.val - st.val)] := by
        simp only [keep, true_and]
        rw [if_neg]; intro h0; rw [h0] at hpcl; simp at hpcl; omega
      rw [hk] at hsp
      exact step_piece PI text ha sep hsep true f Rep ErrRep hpc s p hr st en h1 h2 hb hbe h4 hsp x h
    · rw [if_neg hgt] at h
      have hst' : en.val = st.val := by
        have := hgt; simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at this; omega
      have hk : keep true (((nats text.val).drop st.val).take (en.val - st.val)) = [] := by
        simp [keep, hst']
      rw [hk, List.nil_append] at hsp
      simp only [len_bind] at h
      refine step_end text ha sep hsep true f Rep ErrRep s s st en p h2 h4 ?_ ?_ hr x h
      · intro hl; rw [hsp, if_pos hl]
      · intro hl; rw [hsp, if_neg hl]; rfl

/-! ## `split` -/

/-- `split` reads the pieces of the text in order with the reader, as `foldPieces f` reads them:
to the end, or to the first refusal. -/
theorem split_spec {P E σ ε : Type} (PI : dir.args.Pieces P E) (text : Str)
    (ha : asciiBounded (nats text.val)) (sep : Std.U8) (hsep : sep.val < 0x80) (skip : Bool)
    (f : σ → List Nat → Except ε σ) (Rep : σ → P → Prop) (ErrRep : ε → E → Prop)
    (hpc : PieceSpec PI text f Rep ErrRep) (s0 : σ) (p0 : P) (hr0 : Rep s0 p0)
    (x : core.result.Result Unit E × P) (h : dir.args.split PI text sep skip p0 = ok x) :
    match x.1 with
    | .Ok () => ∃ s', foldPieces f s0 (pieces sep.val skip (nats text.val)) = .ok s' ∧ Rep s' x.2
    | .Err e => ∃ er, foldPieces f s0 (pieces sep.val skip (nats text.val)) = .error er ∧
        ErrRep er e := by
  unfold dir.args.split dir.args.split_loop at h
  let Fin : core.result.Result Unit E × P → Prop := fun y => match y.1 with
    | .Ok () => ∃ s', foldPieces f s0 (pieces sep.val skip (nats text.val)) = .ok s' ∧ Rep s' y.2
    | .Err e => ∃ er, foldPieces f s0 (pieces sep.val skip (nats text.val)) = .error er ∧
        ErrRep er e
  refine (loop_partial
    (fun (y : P × core.result.Result Unit E × Std.Usize × Bool) =>
      (y.2.2.2 = true → y.2.1 = .Ok () ∧ y.2.2.1.val ≤ text.val.length ∧
        isCharBoundary text y.2.2.1.val = true ∧ ∃ s, Rep s y.1 ∧
        foldPieces f s0 (pieces sep.val skip (nats text.val)) =
          foldPieces f s (pieces sep.val skip ((nats text.val).drop y.2.2.1.val))) ∧
      (y.2.2.2 = false → Fin (y.2.1, y.1)))
    Fin _ ?_ _ ?_ _ h)
  rotate_left
  · exact ⟨fun _ => ⟨rfl, (by simp), bnd_zero text, s0, hr0, (by simp)⟩, fun h => (by cases h)⟩
  rintro ⟨pp, oc, st, op⟩ ⟨hopen, hclosed⟩ y hy
  unfold dir.args.split_loop.body at hy
  cases op with
  | false => simp at hy; subst hy; exact hclosed rfl
  | true =>
    obtain ⟨hoc, hst, hbd, s, hr, hread⟩ := hopen rfl
    subst hoc
    simp only [ite_true] at hy
    obtain ⟨⟨r1, p1⟩, h1, hy⟩ := bind_eq_ok hy
    have hp := split_step_spec PI text ha sep hsep skip f Rep ErrRep hpc s pp hr st hst hbd _ h1
    rcases r1 with (_ | nx) | e
    · simp at hy; subst hy
      obtain ⟨s', hra, hr'⟩ := hp
      exact ⟨fun h => (by cases h), fun _ => ⟨s', hread.trans hra, hr'⟩⟩
    · simp at hy; subst hy
      obtain ⟨hnx, hnb, s', hra, hr'⟩ := hp
      exact ⟨fun _ => ⟨rfl, hnx, hnb, s', hr', hread.trans hra⟩, fun h => (by cases h)⟩
    · simp at hy; subst hy
      obtain ⟨er, hra, hre⟩ := hp
      exact ⟨fun h => (by cases h), fun _ => ⟨er, hread.trans hra, hre⟩⟩

end AnonRpcTor.Proofs.Dir
