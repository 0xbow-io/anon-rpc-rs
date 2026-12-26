/-
`Args::next_arg` (`src/dir/lex.rs`) against `Spec.Netdoc.nextArg`: it trims leading SP and TAB,
takes the word up to the next SP or TAB, and skips that octet.
-/
import AnonRpcTor.Proofs.DirLexItem
import AnonRpcTor.Spec.DirArgs

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs AnonRpcTor.Spec.Dir

/-- A run of `p` of length `e` that stops at `e` is `takeWhile`'s and `dropWhile`'s cut. -/
theorem while_cut {α : Type} (p : α → Bool) (l : List α) (e : Nat) (he : e ≤ l.length)
    (hall : ∀ i (_ : i < e) (h' : i < l.length), p l[i] = true)
    (hstop : ∀ h : e < l.length, p l[e] = false) :
    l.takeWhile p = l.take e ∧ l.dropWhile p = l.drop e := by
  induction l generalizing e with
  | nil => simp
  | cons a t ih =>
    cases e with
    | zero =>
      have h0 : p a = false := hstop (by simp)
      simp [h0]
    | succ e =>
      have ha : p a = true := hall 0 (by omega) (by simp)
      have := ih e (by simp at he; omega) (fun i h h' => hall (i + 1) (by omega) (by simp; omega))
        (fun h => hstop (by simp; omega))
      simp [ha, this]

theorem add_one_val (x : Std.Usize) : OkSpec (x + 1#usize) (fun z => z.val = x.val + 1) := by
  refine (okSpec_iff _ _).mpr (fun z hz => ?_)
  have h := UScalar.add_equiv x 1#usize
  rw [hz, Result.match.ok] at h
  simpa using h.2.1

theorem is_space_eq (b : Slice Std.U8) (x : Std.Usize) :
    dir.lex.is_space b x = ok (match b.val[x.val]? with
      | some y => isWs y.val
      | none => false) := by
  unfold dir.lex.is_space
  rw [byte_at_eq, bind_ok]
  cases b.val[x.val]? with
  | none => rfl
  | some y =>
    simp only
    split
    · rfl
    · rfl
    · rename_i h1 h2
      have e1 : y.val ≠ 32 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have e2 : y.val ≠ 9 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp [isWs, e1, e2]

/-- `trim`'s loop: the first index from `j` that is not SP or TAB. -/
theorem trim_loop_spec (b : Slice Std.U8) (j : Std.Usize) (hj : j.val ≤ b.val.length)
    (hall : ∀ i (_ : i < j.val) (h : i < b.val.length), isWs b.val[i].val = true) :
    OkSpec (dir.lex.Args.trim_loop b j) (fun k => k.val ≤ b.val.length ∧
      (∀ i (_ : i < k.val) (h : i < b.val.length), isWs b.val[i].val = true) ∧
      (∀ h : k.val < b.val.length, isWs b.val[k.val].val = false)) := by
  refine (okSpec_iff _ _).mpr (fun k hk => ?_)
  unfold dir.lex.Args.trim_loop at hk
  refine loop_partial (fun x : Std.Usize => x.val ≤ b.val.length ∧
      ∀ i (_ : i < x.val) (h : i < b.val.length), isWs b.val[i].val = true)
    (fun k : Std.Usize => k.val ≤ b.val.length ∧
      (∀ i (_ : i < k.val) (h : i < b.val.length), isWs b.val[i].val = true) ∧
      (∀ h : k.val < b.val.length, isWs b.val[k.val].val = false)) _ ?_ j ⟨hj, hall⟩ k hk
  rintro x ⟨hx, hxa⟩ r hr
  unfold dir.lex.Args.trim_loop.body at hr
  rw [is_space_eq, bind_ok] at hr
  cases hb : b.val[x.val]? with
  | none =>
    rw [hb] at hr
    simp only [Bool.false_eq_true, ite_false, ok.injEq] at hr
    subst hr
    refine ⟨hx, hxa, fun h => ?_⟩
    rw [List.getElem?_eq_getElem h] at hb; cases hb
  | some y =>
    have hlt : x.val < b.val.length := (List.getElem?_eq_some_iff.mp hb).1
    have hy : b.val[x.val] = y := (List.getElem?_eq_some_iff.mp hb).2
    rw [hb] at hr
    simp only at hr
    by_cases hw : isWs y.val = true
    · simp only [hw, ite_true] at hr
      obtain ⟨x1, hx1, hr⟩ := bind_eq_ok hr
      rw [ok.injEq] at hr
      subst hr
      have hv := okSpec_of_eq (add_one_val x) hx1
      refine ⟨by omega, fun i h h' => ?_⟩
      by_cases hi : i < x.val
      · exact hxa i hi h'
      · have : i = x.val := by omega
        subst this; rw [hy]; exact hw
    · simp only [hw, Bool.false_eq_true, ite_false, ok.injEq] at hr
      subst hr
      exact ⟨hx, hxa, fun _ => by rw [hy]; simpa using hw⟩

/-- `space_from`'s loop: the first index from `j` that is SP or TAB, or the length. -/
theorem space_loop_spec (b : Slice Std.U8) (j : Std.Usize) (hj : j.val ≤ b.val.length)
    (hall : ∀ i (_ : i < j.val) (h : i < b.val.length), (!isWs b.val[i].val) = true) :
    OkSpec (dir.lex.space_from_loop b j) (fun k => k.val ≤ b.val.length ∧
      (∀ i (_ : i < k.val) (h : i < b.val.length), (!isWs b.val[i].val) = true) ∧
      (∀ h : k.val < b.val.length, (!isWs b.val[k.val].val) = false)) := by
  refine (okSpec_iff _ _).mpr (fun k hk => ?_)
  unfold dir.lex.space_from_loop at hk
  refine loop_partial (fun x : Std.Usize => x.val ≤ b.val.length ∧
      ∀ i (_ : i < x.val) (h : i < b.val.length), (!isWs b.val[i].val) = true)
    (fun k : Std.Usize => k.val ≤ b.val.length ∧
      (∀ i (_ : i < k.val) (h : i < b.val.length), (!isWs b.val[i].val) = true) ∧
      (∀ h : k.val < b.val.length, (!isWs b.val[k.val].val) = false)) _ ?_ j ⟨hj, hall⟩ k hk
  rintro x ⟨hx, hxa⟩ r hr
  unfold dir.lex.space_from_loop.body at hr
  by_cases hlt : x < Slice.len b
  · simp only [hlt, ↓reduceIte] at hr
    rw [is_space_eq, bind_ok] at hr
    have hlt' : x.val < b.val.length := by scalar_tac
    rw [List.getElem?_eq_getElem hlt'] at hr
    simp only at hr
    by_cases hw : isWs b.val[x.val].val = true
    · simp only [hw, ite_true, ok.injEq] at hr
      subst hr
      exact ⟨hx, hxa, fun _ => by simp [hw]⟩
    · simp only [hw, Bool.false_eq_true, ite_false] at hr
      obtain ⟨x1, hx1, hr⟩ := bind_eq_ok hr
      rw [ok.injEq] at hr
      subst hr
      have hv := okSpec_of_eq (add_one_val x) hx1
      refine ⟨by omega, fun i h h' => ?_⟩
      by_cases hi : i < x.val
      · exact hxa i hi h'
      · have : i = x.val := by omega
        subst this; simpa using hw
  · simp only [hlt, ↓reduceIte, ok.injEq] at hr
    subst hr
    have : b.val.length ≤ x.val := by scalar_tac
    exact ⟨hx, hxa, fun h => by omega⟩

theorem wsU_lt (y : Std.U8) (h : isWs y.val = true) : y.val < 0x80 := by
  simp only [isWs, Bool.or_eq_true, beq_iff_eq] at h; omega

/-- `trim` drops the leading SP and TAB octets. -/
theorem trim_spec (a : dir.lex.Args) (ha : asciiBounded (nats a.rest.val)) :
    OkSpec (dir.lex.Args.trim a) (fun t => t.rest.val = a.rest.val.dropWhile (fun y => isWs y.val)) := by
  unfold dir.lex.Args.trim
  rw [as_bytes_bind]
  refine okSpec_bind (trim_loop_spec a.rest 0#usize (by simp) (by simp)) ?_
  rintro k ⟨hk, hall, hstop⟩
  have hb : isCharBoundary a.rest k.val = true := by
    rcases Nat.eq_zero_or_pos k.val with h0 | hpos
    · simp [isCharBoundary, h0]
    · obtain ⟨i, hi⟩ : ∃ i, k.val = i + 1 := ⟨k.val - 1, by omega⟩
      rw [hi]
      exact bnd_after a.rest ha i _ (List.getElem?_eq_getElem (by omega))
        (wsU_lt _ (hall i (by omega) (by omega)))
  simp only [core.str.Str.get, core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
    hb, ite_true, bind_ok, core.option.Option.unwrap_or, lift]
  refine okSpec_ok ?_
  rw [(while_cut (fun y : Std.U8 => isWs y.val) a.rest.val k.val hk hall hstop).2]
  simp [strFrom, Slice.from_val]

/-- `next_arg` is `nextArg` on the octets. -/
theorem next_arg_spec (a : dir.lex.Args) (ha : asciiBounded (nats a.rest.val)) :
    OkSpec (dir.lex.Args.next_arg a) (fun p =>
      (p.1.map (fun s => nats s.val), nats p.2.rest.val) = nextArg (nats a.rest.val) ∧
      p.2.rest.val <:+ a.rest.val) := by
  unfold dir.lex.Args.next_arg
  refine okSpec_bind (trim_spec a ha) (fun t ht => ?_)
  have hdw : (nats a.rest.val).dropWhile isWs = nats t.rest.val := by
    rw [ht, nats, List.dropWhile_map]; rfl
  rw [show core.str.Str.is_empty t.rest = ok (decide (t.rest.length = 0)) from rfl, bind_ok]
  by_cases hz : t.rest.length = 0
  · simp only [hz, decide_true, ite_true]
    refine okSpec_ok ?_
    have hnil : t.rest.val = [] := List.eq_nil_of_length_eq_zero hz
    exact ⟨by simp [nextArg, hdw, hnil], by rw [ht]; exact List.dropWhile_suffix _⟩
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false]
    rw [as_bytes_bind]
    refine okSpec_bind (space_loop_spec t.rest 0#usize (by simp) (by simp)) ?_
    rintro e ⟨he, hall, hstop⟩
    have hcut := while_cut (fun y : Std.U8 => !isWs y.val) t.rest.val e.val he hall hstop
    have hcb : charBoundary t.rest e.val = true := by
      by_cases hlt : e.val < t.rest.val.length
      · have hw : isWs t.rest.val[e.val].val = true := by simpa using hstop hlt
        simp [charBoundary, List.getElem?_eq_getElem hlt, wsU_lt _ hw]
      · have : e.val = t.rest.length := by simp only [Slice.length]; omega
        simp [charBoundary, this]
    simp only [core.str.Str.get, core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
      hcb, ite_true, bind_ok, core.option.Option.unwrap_or, lift]
    refine okSpec_bind (add_one_val e) (fun i hi => ?_)
    have hta : asciiBounded (nats t.rest.val) :=
      asciiBounded_infix (by rw [ht]; exact (List.dropWhile_suffix _).isInfix) ha
    have hne : nats t.rest.val ≠ [] := by
      simp only [nats, ne_eq, List.map_eq_nil_iff]
      intro h; exact hz (by simp [Slice.length, h])
    have hspec : nextArg (nats a.rest.val) =
        (some (nats (t.rest.val.take e.val)), nats ((t.rest.val.drop e.val).drop 1)) := by
      unfold nextArg
      rw [hdw]
      split
      · exact absurd ‹_› hne
      · rename_i hn
        rw [nats, List.takeWhile_map, List.dropWhile_map]
        have h1 : (fun b : Std.U8 => !isWs b.val) = ((fun b : Nat => !isWs b) ∘ (·.val)) := rfl
        rw [← h1, hcut.1, hcut.2]
        simp [nats, List.map_drop]
    have hsuf : t.rest.val <:+ a.rest.val := by rw [ht]; exact List.dropWhile_suffix _
    rw [hspec]
    by_cases hlt : e.val < t.rest.val.length
    · have hw : isWs t.rest.val[e.val].val = true := by simpa using hstop hlt
      have hb1 : isCharBoundary t.rest i.val = true := by
        rw [hi]; exact bnd_after t.rest hta e.val _ (List.getElem?_eq_getElem hlt) (wsU_lt _ hw)
      simp only [core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hb1,
        ite_true, bind_ok]
      refine okSpec_ok ?_
      refine ⟨?_, ?_⟩
      · simp [strFrom, Slice.from_val, hi, List.drop_drop, Nat.add_comm]
        exact ⟨_, rfl, by simp [Slice.from_val, nats, List.map_take]⟩
      · simp only [strFrom, Slice.from_val]
        exact (List.drop_suffix _ _).trans hsuf
    · have hlen : t.rest.val.length ≤ e.val := by omega
      have hb1 : isCharBoundary t.rest i.val = false := by
        have h2 : t.rest.val[i.val]? = none := List.getElem?_eq_none (by omega)
        simp only [isCharBoundary, h2, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        simp only [Slice.length]; omega
      simp only [core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get, hb1,
        Bool.false_eq_true, ite_false, bind_ok]
      refine okSpec_ok ?_
      refine ⟨?_, ?_⟩
      · simp [List.drop_eq_nil_of_le hlen]
        exact ⟨⟨_, rfl, by simp [Slice.from_val, nats, List.map_take]⟩, by simp [toStr]⟩
      · have e0 : ∀ hh, (toStr "" hh).val = [] := fun _ => by simp [toStr]
        rw [e0]
        exact List.nil_suffix


/-- `args::next` returns `nextArg`'s argument, and what follows it is a suffix. -/
theorem args_next_ok (a : dir.lex.Args) (ha : asciiBounded (nats a.rest.val)) (f t : Str)
    (a1 : dir.lex.Args) (h : dir.args.next a f = ok (.Ok t, a1)) :
    nextArg (nats a.rest.val) = (some (nats t.val), nats a1.rest.val) ∧
    a1.rest.val <:+ a.rest.val := by
  have hO : OkSpec (dir.args.next a f) (fun x => ∀ t a1, x = (.Ok t, a1) →
      nextArg (nats a.rest.val) = (some (nats t.val), nats a1.rest.val) ∧
      a1.rest.val <:+ a.rest.val) := by
    unfold dir.args.next
    refine okSpec_bind (next_arg_spec a ha) ?_
    rintro ⟨o, a'⟩ ⟨hn, hs⟩
    cases o with
    | none => exact okSpec_ok (by rintro t a1 ⟨⟩)
    | some s => exact okSpec_ok (by rintro t a1 ⟨⟩; exact ⟨hn.symm, hs⟩)
  exact okSpec_of_eq hO h t a1 rfl

theorem nextItem_args (t : List Nat) (pos : Nat) (it : Item) (q : Nat)
    (h : nextItem t pos = (.ok (some it), q)) :
    it.args = it.line.drop (it.keyword.length + 1) := by
  unfold nextItem at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · dsimp only at h
      split at h
      · split at h
        · simp at h
        · simp only [Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at h
          rw [← h.1]
      · simp only [Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at h
        rw [← h.1]

/-- `consensus::next_item` returns the item `nextItem` reads at the lexer's position, whose line is
the text from there to the line's end. -/
theorem cnext_item_ok (lexer : dir.lex.Lexer) (hi : Inv lexer)
    (ha : asciiBounded (nats (sv lexer.text))) (item : dir.lex.Item) (l1 : dir.lex.Lexer)
    (h : dir.consensus.next_item lexer = ok (.Ok item, l1)) :
    ∃ it q, nextItem (nats (sv lexer.text)) lexer.position.val = (.ok (some it), q) ∧
      ItemIs item it ∧ item.line = strRange lexer.text lexer.position.val lexer.line_end.val := by
  have hO : OkSpec (dir.consensus.next_item lexer) (fun x => ∀ item l1, x = (.Ok item, l1) →
      ∃ it q, nextItem (nats (sv lexer.text)) lexer.position.val = (.ok (some it), q) ∧
      ItemIs item it ∧ item.line = strRange lexer.text lexer.position.val lexer.line_end.val) := by
    unfold dir.consensus.next_item
    refine okSpec_bind (okSpec_of_spec (next_item_spec lexer hi ha)) ?_
    rintro ⟨r, lx⟩ ⟨-, -, -, hm, hline⟩
    simp only at hm hline
    refine okSpec_bind (branch_ok _) (fun cf hcf => ?_)
    split
    · rename_i v
      have hr := hcf v rfl
      subst hr
      cases v with
      | none =>
        rw [show core.option.Option.ok_or (none : Option dir.lex.Item) dir.ParseError.Keyword =
          ok (.Err dir.ParseError.Keyword) from rfl, bind_ok]
        exact okSpec_ok (by rintro _ _ ⟨⟩)
      | some i =>
        rw [show core.option.Option.ok_or (some i) dir.ParseError.Keyword = ok (.Ok i) from rfl,
          bind_ok]
        refine okSpec_ok ?_
        rintro item l1 ⟨⟩
        rcases hnx : nextItem (nats (sv lexer.text)) lexer.position.val with ⟨m, q⟩
        rw [hnx] at hm
        obtain ⟨-, hm⟩ := hm
        rcases m with e | _ | it
        · cases hm
        · cases hm
        · obtain ⟨i', hi', hii⟩ := hm
          cases hi'
          exact ⟨it, q, rfl, hii, hline _ rfl⟩
    · exact okSpec_bind (okSpec_eq _) (fun x hx => by
        obtain ⟨e, -, rfl⟩ := (from_residual_same _ _).mp hx
        exact okSpec_ok (by rintro _ _ ⟨⟩))
  exact okSpec_of_eq hO h item l1 rfl

/-- A `router_status` entry's nickname and identity are the first two words of the arguments of
the `r` line the text has at the lexer's position (consensus-formats.md item `r`): the nickname
is the first, and the identity is the base64 decoding of the second. -/
theorem router_status_r_text (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (hi : Inv lexer) (ha : asciiBounded (nats (sv lexer.text)))
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    ∃ it q, nextItem (nats (sv lexer.text)) lexer.position.val = (.ok (some it), q) ∧
    ∃ r1 r2, ∃ t : Str, nextArg it.args = (some (nats rs.nickname.val), r1) ∧
      ValidNickname (nats rs.nickname.val) ∧
      nextArg r1 = (some (nats t.val), r2) ∧
      _root_.ct_base64.EncodesEither rs.rsa_identity.val t.val := by
  obtain ⟨item, lexer1, hni, a0, a1, ha0, hn1, hvn, t, a2, hn2, henc⟩ :=
    router_status_r lexer scan rs l sc h
  obtain ⟨it, q, hnx, ⟨hk, hl, hargs, -⟩, hline⟩ := cnext_item_ok lexer hi ha item lexer1 hni
  have ha0' : a0 = { rest := item.args } := by
    simp only [dir.lex.Item.impl.args, ok.injEq] at ha0; exact ha0.symm
  subst ha0'
  have hsplit := nextItem_args _ _ _ _ hnx
  have hav : item.args.val = item.line.val.drop (item.keyword.val.length + 1) := by
    apply nats_inj'.mp
    have e1 : nats (sv item.args) = (nats (sv item.line)).drop ((nats (sv item.keyword)).length + 1) := by
      rw [hargs, hl, hk]; exact hsplit
    simpa [sv, nats, List.map_drop] using e1
  have hai : asciiBounded (nats item.args.val) := by
    refine asciiBounded_infix ?_ ha
    rw [hav, hline]
    exact (List.drop_suffix _ _).isInfix.trans (strRange_infix _ _ _)
  obtain ⟨e1, s1⟩ := args_next_ok _ hai _ _ _ hn1
  have ha1 : asciiBounded (nats a1.rest.val) := asciiBounded_infix s1.isInfix hai
  obtain ⟨e2, -⟩ := args_next_ok _ ha1 _ _ _ hn2
  refine ⟨it, q, hnx, nats a1.rest.val, nats a2.rest.val, t, ?_, hvn, e2, henc⟩
  rw [← hargs]
  exact e1

end AnonRpcTor.Proofs.Dir
