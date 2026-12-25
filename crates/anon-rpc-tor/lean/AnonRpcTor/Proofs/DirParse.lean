/-
Relay fields of a consensus router status entry against `Spec.Dir` (dir-spec).
-/
import AnonRpcTor.Proofs.DirVerify
import AnonRpcTor.Spec.DirParse
import CtBase64.Proofs.Decoding

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Dir
open AnonRpcTor.Proofs (slice_get_usize u8_cases)

theorem in_class_alnum (x : Std.U8) :
    dir.args.in_class x .Alnum = ok (isAlnum x.val) := by
  obtain ⟨n, h, rfl⟩ := u8_cases x
  interval_cases n <;> rfl

theorem byte_in_alnum (bytes : Slice Std.U8) (i : Std.Usize) (h : i.val < bytes.val.length) :
    dir.args.byte_in bytes i .Alnum = ok (isAlnum (bytes.val[i.val]'h).val) := by
  unfold dir.args.byte_in dir.args.byte_at
  simp only [slice_get_usize, bind_ok]
  rw [List.getElem?_eq_getElem h]
  simp only [bind_ok]
  exact in_class_alnum _

/-- `run_end` over letters and digits from 0 reaches the end exactly when every byte is one. -/
theorem run_end_alnum (bytes : Slice Std.U8) :
    dir.args.run_end bytes 0#usize .Alnum true ⦃ e =>
      (e = Slice.len bytes ↔ ∀ b ∈ bytes.val, isAlnum b.val = true) ⦄ := by
  unfold dir.args.run_end dir.args.run_end_loop
  apply loop.spec_decr_nat (fun (s : Std.Usize) => bytes.val.length - s.val)
    (fun s => s.val ≤ bytes.val.length ∧ ∀ j (hj : j < s.val), j < bytes.val.length →
      ∀ h : j < bytes.val.length, isAlnum (bytes.val[j]'h).val = true)
  · intro index ⟨hle, hall⟩
    unfold dir.args.run_end_loop.body
    by_cases hi : index < Slice.len bytes
    · have hiv : index.val < bytes.val.length := by simpa using hi
      simp only [hi, ite_true, byte_in_alnum bytes index hiv, bind_ok]
      by_cases ha : isAlnum (bytes.val[index.val]'hiv).val = true
      · simp only [ha, ite_true]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, fun j hj _ h => ?_, by omega⟩
        by_cases hj' : j < index.val
        · exact hall j hj' h h
        · have : j = index.val := by omega
          subst this; exact ha
      · have : (isAlnum (bytes.val[index.val]'hiv).val = true) = False := by simp [ha]
        simp only [ha, Bool.false_eq_true, ite_false, WP.spec_ok]
        constructor
        · intro e; rw [e] at hiv; simp at hiv
        · intro hb; exact (ha (hb _ (List.getElem_mem hiv))).elim
    · simp only [hi, ite_false, WP.spec_ok]
      have hfull : index.val = bytes.val.length := by
        have : ¬ index.val < bytes.val.length := by simpa using hi
        omega
      constructor
      · intro _ b hb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        exact hall j (by omega) hj hj
      · intro _
        exact UScalar.eq_of_val_eq (by simp [hfull])
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- `valid_nickname` is dir-spec's nickname: 1 to 19 ASCII letters or digits. -/
theorem valid_nickname_spec (s : Str) :
    dir.consensus.valid_nickname s ⦃ b => (b = true ↔ ValidNickname (s.val.map (·.val))) ⦄ := by
  unfold dir.consensus.valid_nickname
  simp only [core.str.Str.len, bind_ok]
  have hlen : (Slice.len s).val = s.val.length := by simp
  by_cases h1 : 1#usize ≤ Slice.len s
  · by_cases h2 : Slice.len s ≤ 19#usize
    · simp only [h1, h2, ite_true, bind_ok]
      unfold dir.args.all_in
      rw [as_bytes_bind]
      have := run_end_alnum s
      obtain ⟨e, he, hev⟩ := spec_ok_exists this
      rw [he, bind_ok, WP.spec_ok]
      have h1' : 1 ≤ s.val.length := by have : (1#usize).val ≤ (Slice.len s).val := h1; simpa using this
      have h2' : s.val.length ≤ 19 := by have : (Slice.len s).val ≤ (19#usize).val := h2; simpa using this
      simp only [decide_eq_true_eq, ValidNickname, List.length_map, List.mem_map]
      rw [hev]
      constructor
      · intro hb; exact ⟨h1', h2', fun b ⟨x, hx, hxb⟩ => hxb ▸ hb x hx⟩
      · intro ⟨_, _, hb⟩ x hx; exact hb _ ⟨x, hx, rfl⟩
    · simp only [h1, h2, ite_true, ite_false, bind_ok, WP.spec_ok, Bool.false_eq_true, false_iff]
      intro ⟨_, h, _⟩
      apply h2
      show (Slice.len s).val ≤ (19#usize).val
      simp at h ⊢; omega
  · simp only [h1, ite_false, bind_ok, WP.spec_ok, Bool.false_eq_true, false_iff]
    intro ⟨h, _, _⟩
    apply h1
    show (1#usize).val ≤ (Slice.len s).val
    simp at h ⊢; omega

/-- `array_of` takes a slice of exactly `N` items. -/
theorem array_of_some (N : Std.Usize) (bytes : Slice Std.U8) (a : Array Std.U8 N)
    (h : dir.args.array_of N bytes = ok (some a)) : a.val = bytes.val := by
  unfold dir.args.array_of core.slice.Slice.split_first_chunk at h
  split at h
  · rename_i hN
    simp at h
    split at h
    · rename_i hle
      simp only [ok.injEq, Option.some.injEq] at h
      subst h
      simp only [Array.make]
      simpa using List.take_of_length_le hle
    · simp at h
  · simp at h

/-- A value `b64_fixed` decodes is what the text encodes in base64, padded or not
(`ct_base64::decode_padding_optional`, through ct-base64's `decode_padding_optional_spec`). -/
theorem b64_fixed_some (N : Std.Usize) (text : Str) (a : Array Std.U8 N)
    (h : dir.args.b64_fixed N text = ok (some a)) :
    _root_.ct_base64.EncodesEither a.val text.val := by
  unfold dir.args.b64_fixed at h
  simp only [core.str.Str.len, bind_ok] at h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  · rw [as_bytes_bind] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have hd := spec_of_eq (_root_.ct_base64.decode_padding_optional_spec text) hr
    cases r with
    | Err _ => simp at h
    | Ok v =>
      simp only at h
      rw [array_of_some N _ a h, deref_val]
      exact hd

set_option hygiene false in
/-- One `?` on a call returning a result and a value: an error ends the entry. -/
local macro "brpair" : tactic => `(tactic| (
  obtain ⟨⟨_ | _, _⟩, _, h⟩ := bind_eq_ok h
  all_goals obtain ⟨_, hcf', h⟩ := bind_eq_ok h
  all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf'
  all_goals subst hcf'
  all_goals try (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h; done)
  all_goals try simp only at h))

set_option hygiene false in
/-- One `?` on a call returning a result. -/
local macro "brone" : tactic => `(tactic| (
  obtain ⟨_ | _, _, h⟩ := bind_eq_ok h
  all_goals obtain ⟨_, hcf', h⟩ := bind_eq_ok h
  all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf'
  all_goals subst hcf'
  all_goals try (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h; done)
  all_goals try simp only at h))

/-- A `router_status` that returns an entry took its nickname and identity from the first two
arguments of its `r` line: the nickname is dir-spec's (1 to 19 ASCII letters or digits), and the
identity is the base64 decoding of the second argument (consensus-formats.md item `r`). -/
theorem router_status_r (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    ∃ item lexer1, dir.consensus.next_item lexer = ok (.Ok item, lexer1) ∧
    ∃ a0 a1, dir.lex.Item.impl.args item = ok a0 ∧
      dir.args.next a0 (toStr "r") = ok (.Ok rs.nickname, a1) ∧
      ValidNickname (rs.nickname.val.map (·.val)) ∧
    ∃ t a2, dir.args.next a1 (toStr "r") = ok (.Ok t, a2) ∧
    _root_.ct_base64.EncodesEither rs.rsa_identity.val t.val := by
  unfold dir.consensus.router_status at h
  obtain ⟨⟨r, lexer1⟩, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok item =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  refine ⟨item, lexer1, hr, ?_⟩
  obtain ⟨a0, ha0, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, a1⟩, hr1, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok nick =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hbv := spec_of_eq (valid_nickname_spec nick) hb
  cases b with
  | false => simp at h
  | true =>
  simp only [ite_true] at h
  obtain ⟨⟨r2, a2⟩, hr2, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => simp at h
  | some rid =>
  simp only at h
  have hrid := b64_fixed_some _ _ _ ho
  -- the remaining steps leave the nickname and identity as they are
  suffices hfin : rs.nickname = nick ∧ rs.rsa_identity = rid by
    obtain ⟨e1, e2⟩ := hfin
    subst e1 e2
    exact ⟨a0, a1, ha0, hr1, hbv.mp rfl, t, a2, hr2, hrid⟩
  brpair  -- third `r` argument
  brpair  -- fourth
  brpair  -- address
  brpair  -- OR port
  brpair  -- dir port
  brone   -- no object
  obtain ⟨_, _, h⟩ := bind_eq_ok h  -- default items
  brpair  -- the section
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h  -- take the items
  brone   -- s
  brone   -- w
  brone   -- m
  brone   -- pr
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨h, _⟩ := h
  subst h
  exact ⟨rfl, rfl⟩

/-! ## Partial correctness of loops with no measure -/

/-- A loop whose every pass keeps `inv` returns, if it returns, a value satisfying `post`. -/
theorem loop_dspec {α β : Type} (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → WP.dspec (body x) (fun r => match r with
      | .done y => post y
      | .cont x' => inv x')) :
    ∀ x, inv x → WP.dspec (loop body x) post := by
  apply loop.fixpoint_induct (body := body)
    (motive := fun f => ∀ x, inv x → WP.dspec (f x) post)
  · apply Lean.Order.admissible_pi; intro x
    apply Lean.Order.admissible_pi; intro _
    exact WP.dspec_func_admissible x post
  · intro f hf x hx
    apply WP.dspec_bind (hBody x hx)
    intro r hr
    cases r with
    | cont x' => exact hf x' hr
    | done y => simpa [WP.dspec_ok] using hr

section OkSpec

unseal Result
attribute [local implicit_reducible] Result

open Aeneas.Data.Coinductive

/-- The effects' weakest precondition that allows any failure: a property of what a computation
returns, when it returns a value. -/
@[reducible] def failWP : EffectWP RustEffect where
  State := Unit
  wp _ _ _ := True

instance : failWP.Monotonic := ⟨fun _ _ _ => trivial⟩
instance : failWP.Conjunctive := ⟨fun _ _ _ => trivial⟩

/-- Every value `m` returns satisfies `p`; failing or diverging is allowed. -/
def OkSpec {α : Type} (m : Result α) (p : α → Prop) : Prop := DWLP failWP m (fun v _ => p v) ()

theorem okSpec_iff {α : Type} (m : Result α) (p : α → Prop) :
    OkSpec m p ↔ ∀ a, m = ok a → p a := by
  constructor
  · intro h a hm
    subst hm
    exact (DWLP.ret_iff (θ := failWP)).mp h
  · intro h
    unfold OkSpec
    cases m using Result.cases with
    | ret a => exact (DWLP.ret_iff (θ := failWP)).mpr (h a rfl)
    | vis i k => exact DWLP.vis trivial
    | div => exact DWLP.div

theorem okSpec_bind {α β : Type} {m : Result α} {k : α → Result β} {p : α → Prop} {q : β → Prop}
    (hm : OkSpec m p) (hk : ∀ a, p a → OkSpec (k a) q) : OkSpec (Std.bind m k) q :=
  DWLP.bind hm (fun a _ ha => hk a ha)

theorem okSpec_admissible {α β : Type} (x : α) (p : β → Prop) :
    Lean.Order.admissible (fun f : α → Result β => OkSpec (f x) p) :=
  Lean.Order.admissible_apply (fun _ m => OkSpec m p) x (DWLP.admissible failWP _ ())

end OkSpec

/-- Partial correctness of a loop with no measure: a value it returns satisfies `post` when every
pass that returns keeps `inv`, or ends with `post`. -/
theorem loop_partial {α β : Type} (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → ∀ r, body x = ok r → match r with
      | .done y => post y
      | .cont x' => inv x') :
    ∀ x, inv x → ∀ y, loop body x = ok y → post y := by
  suffices H : ∀ x, inv x → OkSpec (loop body x) post by
    intro x hx y hy; exact (okSpec_iff _ _).mp (H x hx) y hy
  apply loop.fixpoint_induct (body := body)
    (motive := fun f => ∀ x, inv x → OkSpec (f x) post)
  · apply Lean.Order.admissible_pi; intro x
    apply Lean.Order.admissible_pi; intro _
    exact okSpec_admissible x post
  · intro f hf x hx
    apply okSpec_bind (p := fun r => match r with | .done y => post y | .cont x' => inv x')
      ((okSpec_iff _ _).mpr (hBody x hx))
    intro r hr
    cases r with
    | cont x' => exact hf x' hr
    | done y => exact (okSpec_iff _ _).mpr (fun a ha => by
        simp only [ok.injEq] at ha; subst ha; exact hr)

/-- A section's pass changes the section's state only through `item`. -/
theorem section_step_inv {S : Type} (inst : dir.lex.Section S) (P : S → Prop)
    (hitem : ∀ s i r s', P s → inst.item s i = ok (r, s') → P s')
    (lexer : dir.lex.Lexer) (s : S) (hs : P s) (r : core.result.Result Bool dir.ParseError)
    (l : dir.lex.Lexer) (s' : S) (h : dir.lex.section_step inst lexer s = ok (r, l, s')) : P s' := by
  unfold dir.lex.section_step at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    exact h.2.2 ▸ hs
  | Ok kw =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  cases kw with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; exact h.2.2 ▸ hs
  | some kw =>
  simp only at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true => simp only [ite_true, ok.injEq, Prod.mk.injEq] at h; exact h.2.2 ▸ hs
  | false =>
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨r1, l1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    exact h.2.2 ▸ hs
  | Ok it =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  cases it with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; exact h.2.2 ▸ hs
  | some it =>
  simp only at h
  obtain ⟨⟨r2, s2⟩, hr2, h⟩ := bind_eq_ok h
  have hs2 := hitem s it r2 s2 hs hr2
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    exact h.2.2 ▸ hs2
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only [ok.injEq, Prod.mk.injEq] at h; exact h.2.2 ▸ hs2

/-- A section's result keeps every property its `item` keeps. -/
theorem section_inv {S : Type} (inst : dir.lex.Section S) (P : S → Prop)
    (hitem : ∀ s i r s', P s → inst.item s i = ok (r, s') → P s')
    (lexer : dir.lex.Lexer) (s : S) (hs : P s) (r : core.result.Result Unit dir.ParseError)
    (l : dir.lex.Lexer) (s' : S) (h : dir.lex.section inst lexer s = ok (r, l, s')) : P s' := by
  unfold dir.lex.section dir.lex.section_loop at h
  obtain ⟨⟨t, i, i1, s1, o⟩, hl, h⟩ := bind_eq_ok h
  change ok (o, ({ text := t, position := i, line_end := i1 } : dir.lex.Lexer), s1) =
    ok (r, l, s') at h
  rw [ok.injEq] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  refine loop_partial (fun (x : dir.lex.Lexer × S × core.result.Result Unit dir.ParseError × Bool) => P x.2.1)
    (fun (y : Str × Std.Usize × Std.Usize × S × core.result.Result Unit dir.ParseError) => P y.2.2.2.1)
    _ ?_ _ hs _ hl
  rintro ⟨lx, sx, ox, opx⟩ hx r' hr'
  unfold dir.lex.section_loop.body at hr'
  cases opx with
  | false => simp at hr'; subst hr'; exact hx
  | true =>
    simp only [ite_true] at hr'
    obtain ⟨⟨r3, l3, s3⟩, h3, hr'⟩ := bind_eq_ok hr'
    have := section_step_inv inst P hitem lx sx hx r3 l3 s3 h3
    cases r3 with
    | Ok b =>
      cases b <;> simp at hr' <;> subst hr' <;> exact this
    | Err e => simp at hr'; subst hr'; exact this

set_option hygiene false in
/-- Take a returned value apart through its binds, `if`s and `match`es. -/
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

theorem check_items (s : dir.consensus.RouterScan) (text : Str) (r : core.result.Result Unit dir.ParseError)
    (s1 : dir.consensus.RouterScan) (h : dir.consensus.RouterScan.check s text = ok (r, s1)) :
    s1.items = s.items := by
  unfold dir.consensus.RouterScan.check at h
  crunch
  all_goals (simp at h; obtain ⟨_, h⟩ := h; subst h; rfl)

theorem once_out {T : Type} (slot : Option T) (v : T) (k : Str)
    (r : core.result.Result Unit dir.ParseError) (o : Option T)
    (h : dir.consensus.once slot v k = ok (r, o)) : o = slot ∨ o = some v := by
  unfold dir.consensus.once at h
  dsimp only at h
  cases slot with
  | none => simp [core.option.Option.is_some] at h; exact Or.inr h.2.symm
  | some x => simp [core.option.Option.is_some] at h; exact Or.inl h.2.symm

/-- What `RouterScan`'s `item` leaves as the microdescriptor digest: the one before, or a value
`b64_fixed 32` decoded from an argument. -/
theorem router_item_md (s : dir.consensus.RouterScan) (i : dir.lex.Item)
    (r : core.result.Result Unit dir.ParseError) (s' : dir.consensus.RouterScan)
    (h : dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item s i = ok (r, s')) :
    s'.items.md_digest = s.items.md_digest ∨
      ∃ t d, dir.args.b64_fixed 32#usize t = ok (some d) ∧ s'.items.md_digest = some d := by
  unfold dir.consensus.RouterScan.Insts.Anon_rpc_torDirLexSection.item at h
  crunch
  all_goals (simp at h; obtain ⟨_, h⟩ := h; subst h)
  all_goals (first
    | (left; rfl)
    | (left; simp; done)
    | (left; have hc := check_items _ _ _ _ (by assumption); simp [hc]; done)
    | (exact absurd ‹none = some _› (by simp))
    | (rcases once_out _ _ _ _ _ (by assumption) with hc | hc
       · left; simp [hc]
       · right; exact ⟨_, _, by assumption, by simp [hc]⟩)
    | skip)

theorem of_dspec {α : Type} {x : Result α} {P : α → Prop} {a : α} (h : WP.dspec x P)
    (hx : x = ok a) : P a := by
  subst hx; simpa [WP.dspec_ok] using h

/-- The microdescriptor digests a router scan holds were decoded by `b64_fixed 32`. -/
def MdFrom (sc : dir.consensus.RouterScan) : Prop :=
  ∀ d, sc.items.md_digest = some d → ∃ t, dir.args.b64_fixed 32#usize t = ok (some d)

/-- A `router_status` that returns an entry took its microdescriptor digest from the base64
argument of an `m` line (consensus-formats.md item `m`): the digest is the base64 decoding of a
token. -/
theorem router_status_m (lexer : dir.lex.Lexer) (scan : dir.consensus.RouterScan)
    (rs : dir.consensus.RouterStatus) (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan)
    (h : dir.consensus.router_status lexer scan = ok (.Ok rs, l, sc)) :
    ∃ t, dir.args.b64_fixed 32#usize t = ok (some rs.md_digest) ∧
    _root_.ct_base64.EncodesEither rs.md_digest.val t.val := by
  suffices hm : ∃ t, dir.args.b64_fixed 32#usize t = ok (some rs.md_digest) by
    obtain ⟨t, ht⟩ := hm
    exact ⟨t, ht, b64_fixed_some _ _ _ ht⟩
  unfold dir.consensus.router_status at h
  brpair  -- item
  obtain ⟨_, _, h⟩ := bind_eq_ok h  -- args
  brpair  -- nickname
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false => simp at h
  | true =>
  simp only [ite_true] at h
  brpair  -- identity
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp at h
  | some rid =>
  simp only at h
  brpair
  brpair
  brpair
  brpair
  brpair
  brone
  obtain ⟨ri, hri, h⟩ := bind_eq_ok h
  obtain ⟨⟨r9, lexer2, scan1⟩, hsec, h⟩ := bind_eq_ok h
  have hmd : MdFrom scan1 := by
    refine section_inv _ MdFrom ?_ _ _ ?_ _ _ _ hsec
    · intro s0 i0 r0 s0' hs0 hi0
      rcases router_item_md s0 i0 r0 s0' hi0 with e | ⟨t, d, ht, e⟩
      · intro d hd; rw [e] at hd; exact hs0 d hd
      · intro d' hd'; rw [e] at hd'; simp only [Option.some.injEq] at hd'; subst hd'; exact ⟨t, ht⟩
    · intro d hd
      simp [dir.consensus.RouterItems.Insts.CoreDefaultDefault.default,
        core.option.Option.Insts.CoreDefaultDefault.default,
        alloc.vec.Vec.Insts.CoreDefaultDefault.default] at hri
      subst hri
      simp at hd
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r9 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  obtain ⟨⟨items, ri1⟩, htake, h⟩ := bind_eq_ok h
  have hit : items = scan1.items := by
    simp only [core.mem.take] at htake
    obtain ⟨_, _, htake⟩ := bind_eq_ok htake
    simp only [ok.injEq, Prod.mk.injEq] at htake
    exact htake.1.symm
  subst hit
  brone  -- s
  brone  -- w
  obtain ⟨r12, hr12, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases hmo : scan1.items.md_digest with
  | none =>
    rw [hmo] at hr12
    simp only [dir.consensus.required, ok.injEq] at hr12; subst hr12
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | some d =>
    rw [hmo] at hr12
    simp only [dir.consensus.required, ok.injEq] at hr12; subst hr12
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only at h
    brone  -- pr
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨h, _⟩ := h
    subst h
    exact hmd d hmo

end AnonRpcTor.Proofs.Dir
