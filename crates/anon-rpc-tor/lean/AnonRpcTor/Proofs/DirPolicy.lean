/-
A microdescriptor's port policies (`src/dir/microdesc.rs`) against `Spec.Netdoc`'s `portsRead`
and `policyOf`: `port_range` reads `portRange`, `Ranges`' pieces read `portsRead`, `inverted` is
`invertRanges`, and `port_policy` returns the policy of its arguments. Partial correctness
(`OkSpec`), as for the rest of the lexer.
-/
import AnonRpcTor.Proofs.DirAddr
import AnonRpcTor.Spec.DirPolicy
import AnonRpcTor.Proofs.DirRelay
import AnonRpcTor.Proofs.DirMicrodescParse

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false

/-! ## Ports -/

theorem decMax_of (M : Nat) (l ds : List Nat)
    (h : (match l with | 43 :: d :: r => d :: r | _ => l) = ds) :
    decMax M l = if ds ≠ [] ∧ ds.all isDigit = true ∧ digitsVal ds ≤ M
      then some (digitsVal ds) else none := by
  subst h; rfl

theorem decM_fin (M : Nat) (X : List Nat) (hX : X ≠ []) :
    (if X.all isDigit = true ∧ X.foldl (fun a d => a * 10 + (d - 48)) 0 ≤ M
      then some (X.foldl (fun a d => a * 10 + (d - 48)) 0) else none) =
    (if X ≠ [] ∧ X.all isDigit = true ∧ digitsVal X ≤ M then some (digitsVal X) else none) := by
  by_cases h : X.all isDigit = true ∧ X.foldl (fun a d => a * 10 + (d - 48)) 0 ≤ M
  · rw [if_pos h, if_pos (show X ≠ [] ∧ X.all isDigit = true ∧ digitsVal X ≤ M from
      ⟨hX, h.1, h.2⟩)]; rfl
  · rw [if_neg h, if_neg (show ¬ (X ≠ [] ∧ X.all isDigit = true ∧ digitsVal X ≤ M) from
      fun h' => h ⟨h'.2.1, h'.2.2⟩)]

/-- `from_str` of an unsigned integer type whose maximum is `M` reads `decMax M`, as an option. -/
theorem parseUnsignedDec_decMax (M : Nat) (l : List Std.U8) :
    (parseUnsignedDec M l).toOption = decMax M (nats l) := by
  match l with
  | [] => rfl
  | [b] =>
    have hn : nats [b] = [b.val] := rfl
    have hds : (match [b.val] with | 43 :: d :: r => d :: r | _ => [b.val]) = [b.val] := by
      split
      · rename_i h; simp at h
      · rfl
    simp only [parseUnsignedDec]
    rw [hn, decMax_of _ _ _ hds]
    by_cases hs : b.val = 0x2B ∨ b.val = 0x2D
    · rw [if_pos hs]
      have : isDigit b.val = false := by simp [isDigit]; omega
      rw [if_neg (by simp [this])]; rfl
    · rw [if_neg hs, parseDecDigits_opt _ _ 0 _ (by omega), hn]
      exact decM_fin _ _ (by simp)
  | b :: c :: rest =>
    simp only [parseUnsignedDec]
    by_cases hp : b.val = 0x2B
    · have hn : nats (b :: c :: rest) = 43 :: nats (c :: rest) := by
        show b.val :: nats (c :: rest) = _; rw [hp]
      have hds : (match 43 :: nats (c :: rest) with
          | 43 :: d :: r => d :: r
          | _ => 43 :: nats (c :: rest)) = nats (c :: rest) := rfl
      rw [if_pos hp, parseDecDigits_opt _ _ 0 _ (by omega), hn, decMax_of _ _ _ hds]
      exact decM_fin _ _ (by simp [nats])
    · rw [if_neg hp, parseDecDigits_opt _ _ 0 _ (by omega)]
      have hn : nats (b :: c :: rest) = b.val :: c.val :: nats rest := rfl
      have hds : (match b.val :: c.val :: nats rest with
          | 43 :: d :: r => d :: r
          | _ => b.val :: c.val :: nats rest) = b.val :: c.val :: nats rest := by
        split
        · rename_i h; simp only [List.cons.injEq] at h; omega
        · rfl
      rw [hn, decMax_of _ _ _ hds]
      exact decM_fin _ _ (by simp)

theorem decMax_le {M : Nat} {l : List Nat} {n : Nat} (h : decMax M l = some n) : n ≤ M := by
  have key : ∀ ds : List Nat, (if ds ≠ [] ∧ ds.all isDigit = true ∧ digitsVal ds ≤ M
      then some (digitsVal ds) else none) = some n → n ≤ M := by
    intro ds hd
    by_cases hc : ds ≠ [] ∧ ds.all isDigit = true ∧ digitsVal ds ≤ M
    · rw [if_pos hc] at hd; simp only [Option.some.injEq] at hd; subst hd; exact hc.2.2
    · rw [if_neg hc] at hd; cases hd
  unfold decMax at h
  exact key _ h

/-- `port` reads `decMax 65535`. -/
theorem port_ok (text : Str) (o : Option Std.U16) (h : dir.microdesc.port text = ok o) :
    o.map (·.val) = decMax 65535 (nats text.val) := by
  unfold dir.microdesc.port at h
  simp only [core.str.Str.parse, U16.Insts.CoreStrTraitsFromStrParseIntError,
    U16.Insts.CoreStrTraitsFromStrParseIntError.from_str, bind_ok] at h
  have ho := parseUnsignedDec_decMax 65535 text.val
  cases hp : parseUnsignedDec 65535 text.val with
  | error k =>
    rw [hp] at h ho
    simp only [intResult, ok.injEq] at h; subst h
    rw [← ho]; rfl
  | ok m =>
    rw [hp] at h ho
    simp only [intResult, ok.injEq] at h; subst h
    simp only [Except.toOption] at ho
    have hm := decMax_le ho.symm
    rw [← ho]
    simp only [Option.map_some, Option.some.injEq]
    show (BitVec.ofNat 16 m).toNat = m
    simp; omega

/-! ## Port ranges -/

/-- `port_range` reads `portRange`. -/
theorem port_range_ok (text : Str) (ha : asciiBounded (nats text.val))
    (o : Option (Std.U16 × Std.U16)) (h : dir.microdesc.port_range text = ok o) :
    o.map (fun r => (r.1.val, r.2.val)) = portRange (nats text.val) := by
  unfold dir.microdesc.port_range at h
  simp only [core.str.Str.get, as_bytes_bind, lift, core.option.Option.unwrap_or] at h
  obtain ⟨dash, hdash, h⟩ := bind_eq_ok h
  obtain ⟨⟨low, high⟩, hlh, h⟩ := bind_eq_ok h
  have hab : nats low.val = (if ((nats text.val).takeWhile (· != 45)).length = (nats text.val).length
        then (nats text.val, nats text.val)
        else ((nats text.val).takeWhile (· != 45),
          (nats text.val).drop (((nats text.val).takeWhile (· != 45)).length + 1))).1 ∧
      nats high.val = (if ((nats text.val).takeWhile (· != 45)).length = (nats text.val).length
        then (nats text.val, nats text.val)
        else ((nats text.val).takeWhile (· != 45),
          (nats text.val).drop (((nats text.val).takeWhile (· != 45)).length + 1))).2 := by
    have hlen : (Slice.len text).val = text.val.length := by simp [Slice.len_val, Slice.length]
    by_cases hq : dash = Slice.len text
    · rw [if_pos hq] at hlh
      simp only [ok.injEq, Prod.mk.injEq] at hlh
      obtain ⟨e1, e2⟩ := hlh
      rw [← e1, ← e2]
      obtain ⟨-, hel, hne', -⟩ := byte_from_ok text 0#usize 45#u8 (by simp) dash hdash
      have htw : ((nats text.val).takeWhile (· != 45)).length = (nats text.val).length := by
        apply takeWhile_len_of_index _ 45 _ (le_refl _)
        · intro k hk
          have : k < dash.val := by rw [hq, hlen]; simpa [nats] using hk
          exact nats_ne _ _ _ (hne' k (by simp) this)
        · intro hl; exact absurd hl (lt_irrefl _)
      rw [if_pos htw]; exact ⟨rfl, rfl⟩
    · rw [if_neg hq] at hlh
      have hne : ¬ dash.val = text.val.length := fun h' => hq (UScalar.eq_of_val_eq (by rw [hlen, h']))
      obtain ⟨htw, l0, hl0, hl0v, i1, hi1, hh, hhv⟩ := split_at_first text ha 45#u8 (by decide) dash hdash hne
      have h45 : (45#u8 : Std.U8).val = 45 := rfl
      rw [h45] at htw hl0v
      simp only [hl0, bind_ok, hi1, hh] at hlh
      simp only [ok.injEq, Prod.mk.injEq] at hlh
      obtain ⟨e1, e2⟩ := hlh
      rw [← e1, ← e2]
      have : ¬ ((nats text.val).takeWhile (· != 45)).length = (nats text.val).length := by
        rw [htw]; simpa [nats] using hne
      rw [if_neg this, htw]
      exact ⟨hl0v, hhv⟩
  unfold portRange
  simp only []
  rw [← hab.1, ← hab.2]
  obtain ⟨ol, hol, h⟩ := bind_eq_ok h
  have hl := port_ok low ol hol
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases ol with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ok.injEq] at hcf; subst hcf
    simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      ok.injEq] at h
    subst h
    rw [← hl]; rfl
  | some a =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ok.injEq] at hcf; subst hcf
    simp only at h
    rw [← hl]
    obtain ⟨oh, hoh, h⟩ := bind_eq_ok h
    have hh := port_ok high oh hoh
    obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
    cases oh with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ok.injEq] at hcf1
      subst hcf1
      simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        ok.injEq] at h
      subst h
      rw [← hh]; rfl
    | some b =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ok.injEq] at hcf1
      subst hcf1
      simp only at h
      rw [← hh]
      simp only [Option.map_some]
      by_cases hz : a.val = 0
      · have : (a != 0#u16) = false := by
          simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by simpa using hz)
        rw [this] at h; simp only [Bool.false_eq_true, ite_false, ok.injEq] at h; subst h
        simp [hz]
      · have : (a != 0#u16) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h'; apply hz; rw [h']; rfl
        rw [this] at h; simp only [ite_true] at h
        by_cases hab : a.val ≤ b.val
        · rw [if_pos (by simpa [UScalar.le_equiv] using hab)] at h
          simp only [ok.injEq] at h; subst h
          simp [hz, hab]
        · rw [if_neg (by simpa [UScalar.le_equiv] using hab)] at h
          simp only [ok.injEq] at h; subst h
          simp [hz, hab]

/-! ## The policy a list gives -/

theorem ordered_snoc (prev : Nat) (l : List (Nat × Nat)) (a b : Nat) :
    Ordered prev (l ++ [(a, b)]) ↔
      Ordered prev l ∧ ((l.getLast?.map Prod.snd).getD prev) < a ∧ a ≤ b ∧ b ≤ 65535 := by
  induction l generalizing prev with
  | nil => simp [Ordered]
  | cons r t ih =>
    obtain ⟨x, y⟩ := r
    have e : (((x, y) :: t).getLast?.map Prod.snd).getD prev = (t.getLast?.map Prod.snd).getD y := by
      rw [List.getLast?_cons]
      cases t.getLast? <;> rfl
    rw [e]
    show (prev < x ∧ x ≤ y ∧ y ≤ 65535 ∧ Ordered y (t ++ [(a, b)])) ↔
      (prev < x ∧ x ≤ y ∧ y ≤ 65535 ∧ Ordered y t) ∧ _
    rw [ih y]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

theorem portRange_bounds {p : List Nat} {a b : Nat} (h : portRange p = some (a, b)) :
    1 ≤ a ∧ a ≤ b ∧ b ≤ 65535 := by
  unfold portRange at h
  simp only [] at h
  split at h
  · rename_i a' b' ha hb
    have hb' := decMax_le hb
    by_cases hc : a' ≠ 0 ∧ a' ≤ b'
    · rw [if_pos hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; omega
    · rw [if_neg hc] at h; cases h
  · cases h

theorem eq_dropLast_append {α : Type} {l : List α} {z : α} (h : l.getLast? = some z) :
    l = l.dropLast ++ [z] := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

theorem portStep_ordered (acc acc' : List (Nat × Nat)) (p : List Nat) (ho : Ordered 0 acc)
    (h : portStep acc p = .ok acc') : Ordered 0 acc' := by
  unfold portStep at h
  cases hr : portRange p with
  | none => rw [hr] at h; cases h
  | some ab =>
    obtain ⟨a, b⟩ := ab
    rw [hr] at h
    obtain ⟨h1, h2, h3⟩ := portRange_bounds hr
    simp only [] at h
    cases hl : acc.getLast? with
    | none =>
      rw [hl] at h
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨by omega, h2, h3, trivial⟩
    | some xy =>
      obtain ⟨x, y⟩ := xy
      rw [hl] at h
      simp only [] at h
      have he := eq_dropLast_append hl
      have hod : Ordered 0 (acc.dropLast ++ [(x, y)]) := he ▸ ho
      obtain ⟨hd, hlt, hxy, hy⟩ := (ordered_snoc 0 _ x y).mp hod
      by_cases hc : a ≤ y
      · rw [if_pos hc] at h; cases h
      rw [if_neg hc] at h
      by_cases hj : y + 1 = a
      · rw [if_pos hj] at h
        simp only [Except.ok.injEq] at h; subst h
        exact (ordered_snoc 0 _ x b).mpr ⟨hd, hlt, by omega, h3⟩
      rw [if_neg hj] at h
      by_cases hm : portRangesMax ≤ acc.length
      · rw [if_pos hm] at h; cases h
      rw [if_neg hm] at h
      simp only [Except.ok.injEq] at h; subst h
      refine (ordered_snoc 0 _ a b).mpr ⟨ho, ?_, h2, h3⟩
      rw [hl]; simp; omega

theorem fold_ordered (ps : List (List Nat)) (acc rs : List (Nat × Nat)) (ho : Ordered 0 acc)
    (h : foldPieces portStep acc ps = .ok rs) : Ordered 0 rs := by
  induction ps generalizing acc with
  | nil => simp only [foldPieces, Except.ok.injEq] at h; subst h; exact ho
  | cons p ps ih =>
    simp only [foldPieces] at h
    cases hs : portStep acc p with
    | error e => rw [hs] at h; cases h
    | ok acc' => rw [hs] at h; exact ih acc' (portStep_ordered acc acc' p ho hs) h

/-- The ranges a `PortList` reads are in increasing order, apart, within 1..65535. -/
theorem portsRead_ordered (l : List Nat) (rs : List (Nat × Nat)) (h : portsRead l = .ok rs) :
    Ordered 0 rs :=
  fold_ordered _ [] rs trivial h

/-- The ports a policy holds: those its ranges hold for `accept`, the others of 1..65535 for
`reject`. -/
theorem policy_holds (accept : Bool) (l : List Nat) (rs : List (Nat × Nat))
    (h : portsRead l = .ok rs) (p : Nat) (hp : 1 ≤ p) (hp' : p ≤ 65535) :
    inRanges (policyOf accept rs) p = if accept then inRanges rs p else !inRanges rs p := by
  cases accept with
  | true => rfl
  | false => exact inRanges_invert rs (portsRead_ordered l rs h) p hp hp'

/-! ## The list of ranges -/

/-- The ranges held, as numbers. -/
def rangeVals (l : List (Std.U16 × Std.U16)) : List (Nat × Nat) := l.map fun r => (r.1.val, r.2.val)

/-- A `Ranges` reader holding the ranges `acc` for `field`. -/
def PortRep (field : Str) (acc : List (Nat × Nat)) (r : dir.microdesc.Ranges) : Prop :=
  r.field = field ∧ rangeVals r.allowed.val = acc

/-- The reader's error for a refusal. -/
def PortErr (field : Str) : PolicyRefusal → dir.ParseError → Prop
  | .invalid, e => e = .InvalidArgument field
  | .tooMany, e => e = .TooMany field

theorem port_ranges_max_eq : dir.PORT_RANGES_MAX = 4096#usize := by
  unfold dir.PORT_RANGES_MAX; rfl

theorem set_last_eq {α : Type} (L : List α) (h : 0 < L.length) (x : α) :
    L.set (L.length - 1) x = L.dropLast ++ [x] := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have e : (a :: b :: t').length - 1 = ((b :: t').length - 1) + 1 := by simp
      rw [e, List.set_cons_succ, ih (by simp), List.dropLast_cons₂]; rfl

theorem getLast?_rangeVals (L : List (Std.U16 × Std.U16)) (h : 0 < L.length) :
    (rangeVals L).getLast? =
      some ((L[L.length - 1]'(by omega)).1.val, (L[L.length - 1]'(by omega)).2.val) := by
  simp [rangeVals, List.getLast?_map, List.getLast?_eq_getElem?, h]

theorem u32_of_u16 (a : Std.U16) : (core.convert.num.FromU32U16.from a).val = a.val :=
  core.convert.num.FromU32U16.from_val_eq a

theorem push_eq_ok {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] :=
  (okSpec_iff _ _).mp (push_ok v x) w h

theorem ite_ok {α : Type} {c : Prop} [Decidable c] {a b : Result α} {y : α}
    (h : (if c then a else b) = ok y) : (c ∧ a = ok y) ∨ (¬c ∧ b = ok y) := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl ⟨hc, h⟩
  · rw [if_neg hc] at h; exact Or.inr ⟨hc, h⟩

theorem max_ge (n : Std.Usize) : n ≥ dir.PORT_RANGES_MAX ↔ 4096 ≤ n.val := by
  rw [port_ranges_max_eq, ge_iff_le, UScalar.le_equiv]; rfl

theorem ranges_piece_ok (text : Str) (ha : asciiBounded (nats text.val)) (field : Str) :
    PieceSpec dir.microdesc.Ranges.Insts.Anon_rpc_torDirArgsPieces0ParseError text portStep
      (PortRep field) (PortErr field) := by
  intro acc self st en ⟨hf, hacc⟩ hse hen hb hbe x h
  change dir.microdesc.Ranges.Insts.Anon_rpc_torDirArgsPieces0ParseError.piece self text st en
    = ok x at h
  rw [dir.microdesc.Ranges.Insts.Anon_rpc_torDirArgsPieces0ParseError.piece] at h
  have hro : rangeOk text st.val en.val = true := by simp [rangeOk, hse, hb, hbe]
  simp only [core.str.Str.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get,
    hro, ite_true, bind_ok, lift, core.option.Option.unwrap_or] at h
  have hpa : asciiBounded (nats (strRange text st.val en.val).val) :=
    asciiBounded_infix (strRange_infix _ _ _) ha
  have hpc : nats (strRange text st.val en.val).val =
      ((nats text.val).drop st.val).take (en.val - st.val) := by
    simp [strRange_val, nats, List.map_drop, List.map_take]
  generalize strRange text st.val en.val = pair at h hpa hpc
  rw [← hpc]
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  have hpr := port_range_ok pair hpa o1 ho1
  unfold portStep
  rw [← hpr]
  cases o1 with
  | none =>
    simp only [ok.injEq] at h; subst h
    exact ⟨.invalid, rfl, by rw [hf]; rfl⟩
  | some p =>
    obtain ⟨low, high⟩ := p
    simp only [Option.map_some]
    rw [← hacc]
    obtain ⟨⟨o2, lmb⟩, hlm, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.last_mut at hlm
    have hlenv : (alloc.vec.Vec.len self.allowed).val = self.allowed.val.length := by
      simp [alloc.vec.Vec.len_val]
    have hrl : (rangeVals self.allowed.val).length = self.allowed.val.length := by
      simp [rangeVals]
    by_cases hl : 0 < self.allowed.slice.length
    · rw [dif_pos hl] at hlm
      simp only [ok.injEq, Prod.mk.injEq] at hlm
      obtain ⟨rfl, rfl⟩ := hlm
      have hlv : self.allowed.val = self.allowed.slice.val := rfl
      rw [hlv, getLast?_rangeVals _ (by simpa [Slice.length] using hl)]
      rw [hlv] at hrl hlenv
      generalize hlast : self.allowed.slice.val[self.allowed.slice.length - 1]'(by scalar_tac) =
        last at h
      obtain ⟨i, i1⟩ := last
      simp only []
      rcases ite_ok h with ⟨hc, h⟩ | ⟨hc, h⟩
      · have hc' : low.val ≤ i1.val := by simpa [ge_iff_le, UScalar.le_equiv] using hc
        simp only [ok.injEq] at h; subst h
        rw [if_pos hc']
        exact ⟨.invalid, rfl, by rw [hf]; rfl⟩
      have hc' : ¬ low.val ≤ i1.val := by simpa [ge_iff_le, UScalar.le_equiv] using hc
      rw [if_neg hc']
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      have hi3v : i3.val = i1.val + 1 := by
        have := post_of_eq (U32.add_spec (x := core.convert.num.FromU32U16.from i1) (y := 1#u32)
          (by rw [u32_of_u16]; scalar_tac)) hi3
        rw [this, u32_of_u16]; rfl
      have hiff : (i3 = core.convert.num.FromU32U16.from low) ↔ i1.val + 1 = low.val :=
        ⟨fun e => by have := congrArg UScalar.val e; rw [u32_of_u16] at this; omega,
         fun e => UScalar.eq_of_val_eq (by rw [u32_of_u16]; omega)⟩
      rcases ite_ok h with ⟨hj, h⟩ | ⟨hj, h⟩
      · simp only [ok.injEq] at h; subst h
        rw [if_pos (hiff.mp hj)]
        refine ⟨_, rfl, hf, ?_⟩
        show rangeVals (Slice.from _ _).val = _
        rw [Slice.from_val, set_last_eq _ (by simpa [Slice.length] using hl)]
        simp [rangeVals, List.map_dropLast]
      rw [if_neg (fun e => hj (hiff.mpr e))]
      have hset : (Slice.from (self.allowed.slice.val.set (self.allowed.slice.length - 1) (i, i1))
          (by simp)).val = self.allowed.slice.val := by
        rw [Slice.from_val, ← hlast, List.set_getElem_self]
      rcases ite_ok h with ⟨hm, h⟩ | ⟨hm, h⟩
      · rw [max_ge, hlenv] at hm
        simp only [ok.injEq] at h; subst h
        rw [if_pos (by unfold portRangesMax; rw [hrl]; exact hm)]
        exact ⟨.tooMany, rfl, by rw [hf]; rfl⟩
      rw [max_ge, hlenv] at hm
      rw [if_neg (by unfold portRangesMax; rw [hrl]; exact hm)]
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      simp only [ok.injEq] at h; subst h
      refine ⟨_, rfl, hf, ?_⟩
      have hv := post_of_eq (alloc.vec.Vec.push_spec _ (low, high) (by
        show (Slice.from _ _).val.length < _
        rw [hset]; scalar_tac)) hv1
      show rangeVals v1.val = _
      rw [hv]
      show rangeVals ((Slice.from _ _).val ++ _) = _
      rw [hset]; simp [rangeVals]
    · rw [dif_neg hl] at hlm
      simp only [ok.injEq, Prod.mk.injEq] at hlm
      obtain ⟨rfl, rfl⟩ := hlm
      have hnil : self.allowed.val = [] := by
        have : self.allowed.slice.length = 0 := by omega
        exact List.length_eq_zero_iff.mp this
      rw [hnil]
      rcases ite_ok h with ⟨hm, h⟩ | ⟨hm, h⟩
      · rw [max_ge, hlenv, hnil] at hm; simp at hm
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      simp only [ok.injEq] at h; subst h
      refine ⟨_, rfl, hf, ?_⟩
      have hv := post_of_eq (alloc.vec.Vec.push_spec { slice := self.allowed.slice } (low, high)
        (by show self.allowed.val.length < _; rw [hnil]; simp; scalar_tac)) hv1
      show rangeVals v1.val = _
      rw [hv]
      show rangeVals (self.allowed.val ++ _) = _
      rw [hnil]; rfl

/-! ## The complement -/

theorem try_from_u16_ok (x : Std.U32) (h : x.val ≤ 65535) :
    ∃ y : Std.U16, U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from x = ok (.Ok y) ∧
      y.val = x.val := by
  have hs : U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from x ⦃ r =>
      ∃ y : Std.U16, r = .Ok y ∧ y.val = x.val ⦄ := by
    unfold U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from core.num.tryFromUScalar
    have hc := UScalar.cast_inBounds_spec (src_ty := .U32) (tgt_ty := .U16) x (by scalar_tac)
    simp only [lift, WP.spec_ok] at hc
    simp [show x.val ≤ U16.max by scalar_tac, hc]
  obtain ⟨r, hr, y, rfl, hy⟩ := spec_ok_exists hs
  exact ⟨y, hr, hy⟩

theorem sget {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := rfl

/-- `inverted` keeps the ports of 1..65535 that no range holds, as `invertRanges`. -/
theorem inverted_ok (s : Slice (Std.U16 × Std.U16)) (v : alloc.vec.Vec (Std.U16 × Std.U16))
    (h : dir.microdesc.inverted s = ok v) : rangeVals v.val = invertRanges (rangeVals s.val) := by
  unfold dir.microdesc.inverted dir.microdesc.inverted_loop at h
  obtain ⟨⟨out, prev⟩, hl, h⟩ := bind_eq_ok h
  have hsm : s.val.length ≤ Usize.max := s.property
  have hloop := loop_partial
    (fun (y : alloc.vec.Vec (Std.U16 × Std.U16) × Std.U32 × Std.Usize) =>
      y.2.2.val ≤ s.val.length ∧ y.2.1.val ≤ 65535 ∧ y.1.val.length ≤ y.2.2.val ∧
      invertRanges (rangeVals s.val) =
        rangeVals y.1.val ++ invertFrom y.2.1.val (rangeVals (s.val.drop y.2.2.val)))
    (fun (y : alloc.vec.Vec (Std.U16 × Std.U16) × Std.U32) =>
      y.2.val ≤ 65535 ∧ y.1.val.length ≤ s.val.length ∧
      invertRanges (rangeVals s.val) = rangeVals y.1.val ++ invertFrom y.2.val [])
    _ ?_ _ ⟨by simp, by simp, by simp, by simp [rangeVals]; rfl⟩ _ hl
  · obtain ⟨hp, hlen, hinv⟩ := hloop
    change prev.val ≤ 65535 at hp
    change out.val.length ≤ s.val.length at hlen
    change invertRanges (rangeVals s.val) = rangeVals out.val ++ invertFrom prev.val [] at hinv
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    simp only [lift, ok.injEq] at hi; subst hi
    have hmax : (core.convert.num.FromU32U16.from core.num.U16.MAX).val = 65535 := by
      rw [u32_of_u16]; rfl
    rw [hinv]
    rcases ite_ok h with ⟨hlt, h⟩ | ⟨hlt, h⟩
    · rw [UScalar.lt_equiv, hmax] at hlt
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hi1v : i1.val = prev.val + 1 := by
        have := post_of_eq (U32.add_spec (x := prev) (y := 1#u32) (by scalar_tac)) hi1
        rw [this]; rfl
      obtain ⟨y, hy, hyv⟩ := try_from_u16_ok i1 (by omega)
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      rw [hy] at hr1; simp only [ok.injEq] at hr1; subst hr1
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      simp only [lift, core.result.Result.unwrap_or, ok.injEq] at hi2; subst hi2
      have hv := push_eq_ok h
      rw [hv]
      simp [rangeVals, invertFrom, hlt, hyv, hi1v]; rfl
    · rw [UScalar.lt_equiv, hmax] at hlt
      simp only [ok.injEq] at h; subst h
      simp [invertFrom, hlt]
  · rintro ⟨out, prev, idx⟩ ⟨hi, hp, hlen, hinv⟩ r hr
    change idx.val ≤ s.val.length at hi
    change prev.val ≤ 65535 at hp
    change out.val.length ≤ idx.val at hlen
    change invertRanges (rangeVals s.val) =
      rangeVals out.val ++ invertFrom prev.val (rangeVals (s.val.drop idx.val)) at hinv
    change dir.microdesc.inverted_loop.body s out prev idx = ok r at hr
    unfold dir.microdesc.inverted_loop.body at hr
    have hsl : (Slice.len s).val = s.val.length := by simp [Slice.len_val, Slice.length]
    rcases ite_ok hr with ⟨hlt, hr⟩ | ⟨hlt, hr⟩
    · rw [UScalar.lt_equiv, hsl] at hlt
      obtain ⟨o, ho, hr⟩ := bind_eq_ok hr
      rw [sget, List.getElem?_eq_getElem hlt, ok.injEq] at ho
      subst ho
      have hdrop : rangeVals (s.val.drop idx.val) =
          (s.val[idx.val].1.val, s.val[idx.val].2.val) :: rangeVals (s.val.drop (idx.val + 1)) := by
        rw [List.drop_eq_getElem_cons hlt]; rfl
      obtain ⟨idx1, hidx1, hidv⟩ : ∃ idx1 : Std.Usize, idx + 1#usize = ok idx1 ∧
          idx1.val = idx.val + 1 := by
        have := Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac)
        obtain ⟨z, hz, hp⟩ := spec_ok_exists this
        exact ⟨z, hz, by simpa using hp⟩
      obtain ⟨⟨out1, ph1⟩, hin, hr⟩ := bind_eq_ok hr
      obtain ⟨idx2, hix, hr⟩ := bind_eq_ok hr
      rw [hidx1, ok.injEq] at hix; subst hix
      simp only [ok.injEq] at hr; subst hr
      generalize hq : s.val[idx.val] = q at hin hdrop
      obtain ⟨low, high⟩ := q
      obtain ⟨i1, hi1, hin⟩ := bind_eq_ok hin
      simp only [lift, ok.injEq] at hi1; subst hi1
      obtain ⟨i2, hi2, hin⟩ := bind_eq_ok hin
      have hi2v : i2.val = prev.val + 1 := by
        have := post_of_eq (U32.add_spec (x := prev) (y := 1#u32) (by scalar_tac)) hi2
        rw [this]; rfl
      obtain ⟨out2, ho2, hin⟩ := bind_eq_ok hin
      obtain ⟨ph2, hph2, hin⟩ := bind_eq_ok hin
      simp only [lift, ok.injEq] at hph2; subst hph2
      simp only [ok.injEq, Prod.mk.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      have hhb : high.val ≤ 65535 := by have := high.hBounds; scalar_tac
      refine ⟨by show idx1.val ≤ s.val.length; omega, by rw [u32_of_u16]; exact hhb, ?_, ?_⟩
      · rcases ite_ok ho2 with ⟨hgt, ho2⟩ | ⟨hgt, ho2⟩
        · obtain ⟨r1, hr1, ho2⟩ := bind_eq_ok ho2
          obtain ⟨i3, hi3, ho2⟩ := bind_eq_ok ho2
          obtain ⟨i4, hi4, ho2⟩ := bind_eq_ok ho2
          have hv := push_eq_ok ho2
          show out2.val.length ≤ idx1.val
          rw [hv, hidv]; simp; omega
        · simp only [ok.injEq] at ho2; subst ho2
          show out.val.length ≤ idx1.val
          omega
      · show invertRanges (rangeVals s.val) = rangeVals out2.val ++
          invertFrom (core.convert.num.FromU32U16.from high).val (rangeVals (s.val.drop idx1.val))
        rw [hinv, hdrop, u32_of_u16, hidv]
        rcases ite_ok ho2 with ⟨hgt, ho2⟩ | ⟨hgt, ho2⟩
        · rw [GT.gt, UScalar.lt_equiv, u32_of_u16, hi2v] at hgt
          obtain ⟨y, hy, hyv⟩ := try_from_u16_ok i2 (by have := low.hBounds; scalar_tac)
          obtain ⟨r1, hr1, ho2⟩ := bind_eq_ok ho2
          rw [hy] at hr1; simp only [ok.injEq] at hr1; subst hr1
          obtain ⟨i3, hi3, ho2⟩ := bind_eq_ok ho2
          simp only [lift, core.result.Result.unwrap_or, ok.injEq] at hi3; subst hi3
          obtain ⟨i4, hi4, ho2⟩ := bind_eq_ok ho2
          have hi4v : i4.val = low.val - 1 := by
            have := post_of_eq (U16.sub_spec (x := low) (y := 1#u16) (by scalar_tac)) hi4
            rw [this.1]; rfl
          have hv := push_eq_ok ho2
          rw [hv]
          simp [rangeVals, invertFrom, hgt, hyv, hi2v, hi4v]
        · rw [GT.gt, UScalar.lt_equiv, u32_of_u16, hi2v] at hgt
          simp only [ok.injEq] at ho2; subst ho2
          simp [invertFrom, hgt]
    · rw [UScalar.lt_equiv, hsl] at hlt
      simp only [ok.injEq] at hr; subst hr
      have : s.val.drop idx.val = [] := List.drop_eq_nil_of_le (by omega)
      refine ⟨hp, by show out.val.length ≤ s.val.length; omega, ?_⟩
      show invertRanges (rangeVals s.val) = rangeVals out.val ++ invertFrom prev.val []
      rw [hinv, this]; rfl

/-! ## The item's arguments -/

theorem asciiBounded_infix_nat {a b : List Nat} (h : a <:+: b) (hb : asciiBounded b) :
    asciiBounded a := by
  obtain ⟨u, v, rfl⟩ := h
  intro i hi hx hy
  have := hb (u.length + i) (by simp; omega)
  simp only [List.getElem!_eq_getElem?_getD] at this hx hy ⊢
  apply this
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
      Nat.add_sub_cancel_left]
    exact hx
  · rw [show u.length + i + 1 = u.length + (i + 1) by omega,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
      Nat.add_sub_cancel_left]
    exact hy

theorem nextArg_infix (l w : List Nat) (h : (nextArg l).1 = some w) : w <:+: l := by
  unfold nextArg at h
  have hs : l.dropWhile isWs <:+: l := (List.dropWhile_suffix _).isInfix
  generalize hd : l.dropWhile isWs = d at h hs
  cases d with
  | nil => simp at h
  | cons x xs =>
    simp only [Option.some.injEq] at h
    subst h
    exact (List.takeWhile_prefix _).isInfix.trans hs

theorem lit_accept : nats (toStr "accept").val = ascii "accept" := by decide +kernel
theorem lit_reject : nats (toStr "reject").val = ascii "reject" := by decide +kernel

/-- `port_policy` reads a `p`/`p6` item's arguments: `accept` or `reject`, then a `PortList`
that `portsRead` reads, and returns the ports the policy holds (dir-spec
computing-microdescriptors.md). -/
theorem port_policy_ok (a : dir.lex.Args) (ha : asciiBounded (nats a.rest.val)) (field : Str)
    (pol : dir.microdesc.PortPolicy) (a1 : dir.lex.Args)
    (h : dir.microdesc.port_policy a field = ok (.Ok pol, a1)) :
    PolicyText (nats a.rest.val) (rangeVals pol.allowed.val) := by
  unfold dir.microdesc.port_policy at h
  obtain ⟨⟨r, a2⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only at h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    obtain ⟨e', -, rfl⟩ := (from_residual_same _ _).mp hr1
    simp at h
  | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only at h
    obtain ⟨hn1, hs1⟩ := args_next_ok a ha field t a2 hn
    have ha2 : asciiBounded (nats a2.rest.val) := asciiBounded_infix hs1.isInfix ha
    -- the second argument and its ranges
    have tail : ∀ (acc : Bool) (r1 : core.result.Result Str dir.ParseError) (a3 : dir.lex.Args)
        (k : core.result.Result dir.microdesc.PortPolicy dir.ParseError × dir.lex.Args)
        (hk : dir.args.next a2 field = ok (r1, a3)) (fin : dir.microdesc.Ranges →
          Result (core.result.Result dir.microdesc.PortPolicy dir.ParseError × dir.lex.Args))
        (hfin : ∀ parsed rs, PortRep field rs parsed → ∀ y, fin parsed = ok y → y.1 = .Ok pol →
          rangeVals pol.allowed.val = policyOf acc rs)
        (hrest : (do
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (r2, parsed) ← dir.args.split
              dir.microdesc.Ranges.Insts.Anon_rpc_torDirArgsPieces0ParseError
              val1 44#u8 false { allowed := (alloc.vec.Vec.new (Std.U16 × Std.U16)), field }
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue _ => fin parsed
            | core.ops.control_flow.ControlFlow.Break residual => do
              let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                dir.microdesc.PortPolicy (core.convert.FromSame dir.ParseError) residual
              ok (r3, a3)
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              dir.microdesc.PortPolicy (core.convert.FromSame dir.ParseError) residual
            ok (r2, a3)) = ok (.Ok pol, a1)),
        ∃ ranges : List Nat, (nextArg (nats a2.rest.val)).1 = some ranges ∧
          ∃ rs, portsRead ranges = .ok rs ∧ rangeVals pol.allowed.val = policyOf acc rs := by
      intro acc r1 a3 k hk fin hfin hrest
      obtain ⟨cf1, hcf1, hrest⟩ := bind_eq_ok hrest
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1; subst hcf1
        simp only at hrest
        obtain ⟨r3, hr3, hrest⟩ := bind_eq_ok hrest
        obtain ⟨e', -, rfl⟩ := (from_residual_same _ _).mp hr3
        simp at hrest
      | Ok t2 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1; subst hcf1
        simp only at hrest
        obtain ⟨hn2, -⟩ := args_next_ok a2 ha2 field t2 a3 hk
        have hw : (nextArg (nats a2.rest.val)).1 = some (nats t2.val) := by rw [hn2]
        have ht2 : asciiBounded (nats t2.val) :=
          asciiBounded_infix_nat (nextArg_infix _ _ hw) ha2
        refine ⟨nats t2.val, hw, ?_⟩
        obtain ⟨⟨r2, parsed⟩, hsp, hrest⟩ := bind_eq_ok hrest
        have hss := split_spec _ t2 ht2 44#u8 (by decide) false portStep (PortRep field)
          (PortErr field) (ranges_piece_ok t2 ht2 field) [] _ ⟨rfl, rfl⟩ _ hsp
        obtain ⟨cf2, hcf2, hrest⟩ := bind_eq_ok hrest
        cases r2 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2; subst hcf2
          simp only at hrest
          obtain ⟨r3, hr3, hrest⟩ := bind_eq_ok hrest
          obtain ⟨e', -, rfl⟩ := (from_residual_same _ _).mp hr3
          simp at hrest
        | Ok u =>
          cases u
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2; subst hcf2
          simp only at hrest
          obtain ⟨s', hfold, hrep⟩ := hss
          exact ⟨s', hfold, hfin parsed s' hrep _ hrest (by rfl)⟩
    rw [str_eq_ok, lit_accept] at h
    simp only [bind_ok] at h
    by_cases hacc : nats t.val = ascii "accept"
    · rw [if_pos (by simpa using hacc)] at h
      obtain ⟨⟨r1, a3⟩, hk, h⟩ := bind_eq_ok h
      obtain ⟨ranges, hr, rs, hrs, hpol⟩ := tail true r1 a3 (.Ok pol, a1) hk
        (fun parsed => ok (core.result.Result.Ok { allowed := parsed.allowed }, a3))
        (by
          intro parsed rs hrep y hy hy1
          simp only [ok.injEq] at hy; subst hy
          simp only [core.result.Result.Ok.injEq] at hy1; subst hy1
          exact hrep.2)
        h
      refine ⟨nats t.val, nats a2.rest.val, ranges, hn1, hr, Or.inl hacc, rs, hrs, ?_⟩
      rw [hpol, hacc]; simp
    · rw [if_neg (by simpa using hacc)] at h
      rw [str_eq_ok, lit_reject] at h
      simp only [bind_ok] at h
      by_cases hrej : nats t.val = ascii "reject"
      · rw [if_pos (by simpa using hrej)] at h
        obtain ⟨⟨r1, a3⟩, hk, h⟩ := bind_eq_ok h
        obtain ⟨ranges, hr, rs, hrs, hpol⟩ := tail false r1 a3 (.Ok pol, a1) hk
          (fun parsed => do
            let allowed ← dir.microdesc.inverted (alloc.vec.Vec.deref parsed.allowed)
            ok (core.result.Result.Ok { allowed }, a3))
          (by
            intro parsed rs hrep y hy hy1
            obtain ⟨v, hv, hy⟩ := bind_eq_ok hy
            simp only [ok.injEq] at hy; subst hy
            simp only [core.result.Result.Ok.injEq] at hy1; subst hy1
            have := inverted_ok _ v hv
            show rangeVals v.val = policyOf false rs
            rw [this, deref_val, hrep.2]; rfl)
          h
        refine ⟨nats t.val, nats a2.rest.val, ranges, hn1, hr, Or.inr hrej, rs, hrs, ?_⟩
        have hne : ascii "reject" ≠ ascii "accept" := by decide
        rw [hpol, hrej]; simp [policyOf, hne]
      · rw [if_neg (by simpa using hrej)] at h
        simp at h

/-! ## Family ids -/

/-- What a `family-ids` argument `w` gives: an ed25519 key whose unpadded base64 follows the
`ed25519:` prefix, or, without the prefix, the argument as text. -/
def FamilyIdOf (w : List Nat) : dir.microdesc.FamilyId → Prop
  | .Ed25519 k => ed25519Prefix <+: w ∧ ∃ u : List Std.U8, nats u = w.drop 8 ∧
      _root_.ct_base64.Encodes .StandardUnpadded k.val u
  | .Unrecognized t => nats t.val = w ∧ ¬ ed25519Prefix <+: w

theorem b64_unpadded_some (N : Std.Usize) (text : Str) (a : Array Std.U8 N)
    (h : dir.args.b64_unpadded_fixed N text = ok (some a)) :
    _root_.ct_base64.Encodes .StandardUnpadded a.val text.val := by
  unfold dir.args.b64_unpadded_fixed at h
  simp only [core.str.Str.len, bind_ok] at h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  · rw [as_bytes_bind] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    unfold dir.args.base64_unpadded at ho
    obtain ⟨r, hr, ho⟩ := bind_eq_ok ho
    have hd := spec_of_eq (_root_.ct_base64.decode_spec text .StandardUnpadded) hr
    cases r with
    | Err _ => simp only [decodedOk, ok.injEq] at ho; subst ho; simp at h
    | Ok v =>
      simp only [decodedOk, ok.injEq] at ho; subst ho
      simp only at h
      rw [array_of_some N _ a h, deref_val]
      exact hd

theorem family_ids_max_eq : dir.FAMILY_IDS_MAX = 64#usize := by unfold dir.FAMILY_IDS_MAX; rfl

theorem lit_ed25519_prefix : nats dir.microdesc.ED25519_PREFIX.val = ed25519Prefix := by
  unfold dir.microdesc.ED25519_PREFIX; decide +kernel

theorem isPrefixOf_iff {l1 l2 : List Nat} : l1.isPrefixOf l2 = true ↔ l1 <+: l2 := by
  simp [List.isPrefixOf_iff_prefix]

theorem encodes_ne_nil {k : Array Std.U8 32#usize} :
    ¬ _root_.ct_base64.Encodes .StandardUnpadded k.val [] := by
  intro h
  have h1 := h.1
  rw [show k.val.length = 32 from by simp] at h1
  revert h1; decide

/-- One `family-ids` argument the reader takes: the ids held are fewer than `FAMILY_IDS_MAX`, and
it adds the id the argument gives. -/
theorem family_argument_ok (st : dir.microdesc.FamilyIds) (w : Str) (st' : dir.microdesc.FamilyIds)
    (h : dir.microdesc.FamilyIds.Insts.Anon_rpc_torDirArgsArguments.argument st w = ok (.Ok (), st')) :
    st.ids.val.length < familyIdsMax ∧ ∃ id, st'.ids.val = st.ids.val ++ [id] ∧
      FamilyIdOf (nats w.val) id := by
  unfold dir.microdesc.FamilyIds.Insts.Anon_rpc_torDirArgsArguments.argument at h
  simp only [family_ids_max_eq, ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val] at h
  have h64 : (64#usize : Std.Usize).val = 64 := rfl
  rw [h64] at h
  by_cases hm : 64 ≤ st.ids.length
  · rw [if_pos hm] at h; simp at h
  rw [if_neg hm] at h
  have hlt : st.ids.val.length < familyIdsMax := by
    unfold familyIdsMax; simpa [alloc.vec.Vec.length] using hm
  refine ⟨hlt, ?_⟩
  rw [has_prefix_eq, bind_ok, lit_ed25519_prefix] at h
  by_cases hp : ed25519Prefix.isPrefixOf (nats w.val) = true
  · rw [if_pos hp] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v : i1.val = 8 := by
      simp only [core.str.Str.len, ok.injEq] at hi1; subst hi1
      unfold dir.microdesc.ED25519_PREFIX; simp [Slice.len_val, Slice.length]; decide +kernel
    simp only [core.str.Str.get, lift, bind_ok] at h
    obtain ⟨o, hoget, h⟩ := bind_eq_ok h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp at h
    | some key =>
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hv' := push_eq_ok hv
      refine ⟨.Ed25519 key, hv', isPrefixOf_iff.mp hp, ?_⟩
      have he := b64_unpadded_some _ _ key ho1
      unfold core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get at hoget
      split at hoget
      · simp only [ok.injEq] at hoget; subst hoget
        simp only [core.option.Option.unwrap_or] at he
        refine ⟨(strFrom w i1.val).val, ?_, he⟩
        rw [hi1v]
        have hs : (strFrom w 8).val = w.val.drop 8 := by simp only [strFrom, Slice.from_val]
        rw [hs]; simp only [nats, List.map_drop]
      · simp only [ok.injEq] at hoget; subst hoget
        simp only [core.option.Option.unwrap_or] at he
        have h1 := he.1
        rw [show key.val.length = 32 from by simp] at h1
        exact absurd h1 (by decide +kernel)
  · rw [if_neg hp] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hv' := push_eq_ok hv
    exact ⟨.Unrecognized w, hv', rfl, fun hc => hp (isPrefixOf_iff.mpr hc)⟩

theorem family_read (a0 : dir.microdesc.FamilyIds) (ws : List Str) (a' : dir.microdesc.FamilyIds)
    (h : ArgsRead dir.microdesc.FamilyIds.Insts.Anon_rpc_torDirArgsArguments a0 ws a' (.Ok ()))
    (h0 : a0.ids.val.length ≤ familyIdsMax) :
    a'.ids.val.length ≤ familyIdsMax ∧ ∃ ids, a'.ids.val = a0.ids.val ++ ids ∧
      List.Forall₂ FamilyIdOf (ws.map fun w => nats w.val) ids := by
  generalize ho : (core.result.Result.Ok () : core.result.Result Unit dir.ParseError) = o at h
  induction h with
  | done a => exact ⟨h0, [], by simp, by simp⟩
  | refuse _ => cases ho
  | cons hw _ ih =>
    obtain ⟨hlt, id, hid, hof⟩ := family_argument_ok _ _ _ hw
    obtain ⟨hl, ids, hids, hall⟩ := ih (by rw [hid]; simp; omega) ho
    exact ⟨hl, id :: ids, by rw [hids, hid]; simp, .cons hof hall⟩

/-- `family_ids` reads the item's arguments in order, each to the id it gives, and holds at most
`familyIdsMax`. -/
theorem family_ids_ok (v : dir.lex.Args) (ha : asciiBounded (nats v.rest.val))
    (ids : alloc.vec.Vec dir.microdesc.FamilyId) (a1 : dir.lex.Args)
    (h : dir.microdesc.family_ids v = ok (.Ok ids, a1)) :
    ids.val.length ≤ familyIdsMax ∧ ∃ ws, Words (nats v.rest.val) ws ∧
      List.Forall₂ FamilyIdOf ws ids.val := by
  unfold dir.microdesc.family_ids at h
  obtain ⟨⟨r, v1, fam⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨ws, hread, hwords, -⟩ := okSpec_of_eq (each_arg_spec _ v _ ha) he
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  rcases r with ⟨⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨hl, ids', hids, hall⟩ := family_read _ ws fam hread (by simp)
    refine ⟨hl, _, hwords rfl, ?_⟩
    rw [hids]; simpa using hall
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only at h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    obtain ⟨e', -, rfl⟩ := (from_residual_same _ _).mp hr1
    simp at h

/-! ## The microdescriptor's fields -/

theorem md_lit_ntor : nats (toStr "ntor-onion-key").val = ascii "ntor-onion-key" := by decide +kernel
theorem md_lit_family : nats (toStr "family-ids").val = ascii "family-ids" := by decide +kernel
theorem md_lit_p : nats (toStr "p").val = ascii "p" := by decide +kernel
theorem md_lit_p6 : nats (toStr "p6").val = ascii "p6" := by decide +kernel
theorem md_lit_id : nats (toStr "id").val = ascii "id" := by decide +kernel

/-- What a microdescriptor's fields hold, against the text `T`: each port policy is the policy of
a `p` (or `p6`) line of `T`, and the family ids are those its `family-ids` line's arguments
give. -/
def MdFields (T : Str) (f : dir.microdesc.Fields) : Prop :=
  (∀ pol, f.ipv4_policy = some pol → ∃ i : dir.lex.Item, StrIn i.line T ∧
    nats i.keyword.val = ascii "p" ∧ PolicyText (nats i.args.val) (rangeVals pol.allowed.val)) ∧
  (∀ pol, f.ipv6_policy = some pol → ∃ i : dir.lex.Item, StrIn i.line T ∧
    nats i.keyword.val = ascii "p6" ∧ PolicyText (nats i.args.val) (rangeVals pol.allowed.val)) ∧
  (∀ ids, f.family_ids = some ids → ids.val.length ≤ familyIdsMax ∧ ∃ i : dir.lex.Item,
    StrIn i.line T ∧ nats i.keyword.val = ascii "family-ids" ∧
    ∃ ws, Words (nats i.args.val) ws ∧ List.Forall₂ FamilyIdOf ws ids.val)

set_option hygiene false in
/-- Take a returned value apart through its binds, `if`s and `match`es. -/
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

set_option hygiene false in
/-- Close a branch whose fields keep the three that `MdFields` reads. -/
local macro "kept" : tactic => `(tactic| (
  all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h)
  all_goals (first | exact hs | skip)))

theorem fields_item_md (T : Str) (ha : asciiBounded (nats T.val)) (s : dir.microdesc.Fields)
    (i : dir.lex.Item) (hs : MdFields T s) (hin : StrIn i.line T) (hk : KasShape i) :
    OkSpec (dir.microdesc.Fields.Insts.Anon_rpc_torDirLexSection.item s i)
      (fun x => MdFields T x.2) := by
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨r, s'⟩ h
  have hargs := item_args_ascii ha hin hk
  unfold dir.microdesc.Fields.Insts.Anon_rpc_torDirLexSection.item at h
  simp only [dir.lex.Item.impl.args, str_eq_ok, bind_ok, md_lit_ntor, md_lit_family, md_lit_p,
    md_lit_p6, md_lit_id] at h
  by_cases h1 : nats i.keyword.val = ascii "ntor-onion-key"
  · simp only [h1, decide_true, ite_true] at h
    crunch
    kept
  simp only [h1, decide_false, Bool.false_eq_true, ite_false] at h
  by_cases h2 : nats i.keyword.val = ascii "family-ids"
  · simp only [h2, decide_true, ite_true] at h
    obtain ⟨⟨r0, a1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    rcases r0 with ids | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨⟨r1, o⟩, ho, h⟩ := bind_eq_ok h
      have hof := md_once_out _ _ _ _ _ ho
      obtain ⟨hl, ws, hw, hall⟩ := family_ids_ok _ hargs ids a1 hp
      crunch
      all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h)
      all_goals (refine ⟨hs.1, hs.2.1, fun ids' hids' => ?_⟩
                 rcases hof with hc | hc
                 · exact hs.2.2 ids' (by simpa [hc] using hids')
                 · simp only [hc, Option.some.injEq] at hids'; subst hids'
                   exact ⟨hl, i, hin, h2, ws, hw, hall⟩)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      crunch
      kept
  simp only [h2, decide_false, Bool.false_eq_true, ite_false] at h
  by_cases h3 : nats i.keyword.val = ascii "p"
  · simp only [h3, decide_true, ite_true] at h
    obtain ⟨⟨r0, a1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    rcases r0 with pol | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨⟨r1, o⟩, ho, h⟩ := bind_eq_ok h
      have hof := md_once_out _ _ _ _ _ ho
      have hpt := port_policy_ok _ hargs _ pol a1 hp
      crunch
      all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h)
      all_goals (refine ⟨fun pol' hpol' => ?_, hs.2.1, hs.2.2⟩
                 rcases hof with hc | hc
                 · exact hs.1 pol' (by simpa [hc] using hpol')
                 · simp only [hc, Option.some.injEq] at hpol'; subst hpol'
                   exact ⟨i, hin, h3, hpt⟩)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      crunch
      kept
  simp only [h3, decide_false, Bool.false_eq_true, ite_false] at h
  by_cases h4 : nats i.keyword.val = ascii "p6"
  · simp only [h4, decide_true, ite_true] at h
    obtain ⟨⟨r0, a1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    rcases r0 with pol | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      obtain ⟨⟨r1, o⟩, ho, h⟩ := bind_eq_ok h
      have hof := md_once_out _ _ _ _ _ ho
      have hpt := port_policy_ok _ hargs _ pol a1 hp
      crunch
      all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h)
      all_goals (refine ⟨hs.1, fun pol' hpol' => ?_, hs.2.2⟩
                 rcases hof with hc | hc
                 · exact hs.2.1 pol' (by simpa [hc] using hpol')
                 · simp only [hc, Option.some.injEq] at hpol'; subst hpol'
                   exact ⟨i, hin, h4, hpt⟩)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      crunch
      kept
  simp only [h4, decide_false, Bool.false_eq_true, ite_false] at h
  crunch
  kept

set_option hygiene false in
/-- `crunch` without taking pairs apart. -/
local macro "crunch1" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

theorem policy_slot (T : Str) (kw : List Nat) (o : Option dir.microdesc.PortPolicy)
    (v : dir.microdesc.PortPolicy)
    (hP : ∀ pol, o = some pol → ∃ i : dir.lex.Item, StrIn i.line T ∧ nats i.keyword.val = kw ∧
      PolicyText (nats i.args.val) (rangeVals pol.allowed.val))
    (h : dir.microdesc.or_default dir.microdesc.PortPolicy.Insts.CoreDefaultDefault o = ok v) :
    v.allowed.val = [] ∨ ∃ i : dir.lex.Item, StrIn i.line T ∧ nats i.keyword.val = kw ∧
      PolicyText (nats i.args.val) (rangeVals v.allowed.val) := by
  unfold dir.microdesc.or_default at h
  cases o with
  | none =>
    left
    simp only [dir.microdesc.PortPolicy.Insts.CoreDefaultDefault,
      dir.microdesc.PortPolicy.Insts.CoreDefaultDefault.default] at h
    obtain ⟨w, hw, h⟩ := bind_eq_ok h
    simp only [ok.injEq] at h; subst h
    simp [alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default] at hw
    subst hw; rfl
  | some p =>
    simp only [ok.injEq] at h; subst h
    exact Or.inr (hP _ rfl)

theorem family_slot (T : Str) (o : Option (alloc.vec.Vec dir.microdesc.FamilyId))
    (inst : core.default.Default (alloc.vec.Vec dir.microdesc.FamilyId))
    (hinst : ∀ d, inst.default = ok d → d.val = [])
    (v : alloc.vec.Vec dir.microdesc.FamilyId)
    (hP : ∀ ids, o = some ids → ids.val.length ≤ familyIdsMax ∧ ∃ i : dir.lex.Item,
      StrIn i.line T ∧ nats i.keyword.val = ascii "family-ids" ∧
      ∃ ws, Words (nats i.args.val) ws ∧ List.Forall₂ FamilyIdOf ws ids.val)
    (h : dir.microdesc.or_default inst o = ok v) :
    v.val = [] ∨ v.val.length ≤ familyIdsMax ∧ ∃ i : dir.lex.Item,
      StrIn i.line T ∧ nats i.keyword.val = ascii "family-ids" ∧
      ∃ ws, Words (nats i.args.val) ws ∧ List.Forall₂ FamilyIdOf ws v.val := by
  unfold dir.microdesc.or_default at h
  cases o with
  | none => exact Or.inl (hinst v h)
  | some p =>
    simp only [ok.injEq] at h; subst h
    exact Or.inr (hP _ rfl)

/-- A microdescriptor `parse_document` returns exits to the ports of its `p` line's policy, or to
none without one, and likewise over IPv6 with `p6` (dir-spec computing-microdescriptors.md); its
family ids are those of its `family-ids` line's arguments, at most `familyIdsMax`, or none. -/
theorem parse_document_fields (lexer : dir.lex.Lexer) (md : dir.microdesc.Microdesc)
    (l : dir.lex.Lexer) (ha : asciiBounded (nats lexer.text.val))
    (h : dir.microdesc.parse_document lexer = ok (.Ok md, l)) :
    (md.ipv4_policy.allowed.val = [] ∨ ∃ i : dir.lex.Item, StrIn i.line lexer.text ∧
      nats i.keyword.val = ascii "p" ∧
      PolicyText (nats i.args.val) (rangeVals md.ipv4_policy.allowed.val)) ∧
    (md.ipv6_policy.allowed.val = [] ∨ ∃ i : dir.lex.Item, StrIn i.line lexer.text ∧
      nats i.keyword.val = ascii "p6" ∧
      PolicyText (nats i.args.val) (rangeVals md.ipv6_policy.allowed.val)) ∧
    (md.family_ids.val = [] ∨ md.family_ids.val.length ≤ familyIdsMax ∧ ∃ i : dir.lex.Item,
      StrIn i.line lexer.text ∧ nats i.keyword.val = ascii "family-ids" ∧
      ∃ ws, Words (nats i.args.val) ws ∧ List.Forall₂ FamilyIdOf ws md.family_ids.val) := by
  have hsec : ∀ r0 lexer1, dir.lex.Lexer.next_item lexer = ok (r0, lexer1) →
      ∀ f r2 lexer2 f1, dir.microdesc.Fields.Insts.CoreDefaultDefault.default = ok f →
      dir.lex.section dir.microdesc.Fields.Insts.Anon_rpc_torDirLexSection lexer1 f =
        ok (r2, lexer2, f1) → MdFields lexer.text f1 := by
    intro r0 lexer1 hn f r2 lexer2 f1 hf hs
    have ht := (okSpec_of_eq (next_item_line lexer) hn).1
    have hP := (okSpec_of_eq (section_kas _ (MdFields lexer.text) lexer1
      (fun s i hs hin hk => fields_item_md lexer.text ha s i hs (ht ▸ hin) hk) f ?_) hs).2
    · exact hP
    simp [dir.microdesc.Fields.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default] at hf
    subst hf
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hvec : ∀ d, (alloc.vec.Vec.Insts.CoreDefaultDefault dir.microdesc.FamilyId).default = ok d →
      d.val = [] := by
    intro d hd
    simp [alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default] at hd
    subst hd; rfl
  unfold dir.microdesc.parse_document at h
  crunch1
  all_goals (try (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h; done))
  all_goals (try (obtain ⟨e, he⟩ := residual_err _ _ (by assumption); subst he; simp at h; done))
  all_goals (simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
             obtain ⟨h, _⟩ := h
             subst h)
  all_goals (have hk := hsec _ _ (by assumption) _ _ _ _ (by assumption) (by assumption)
             exact ⟨policy_slot _ _ _ _ hk.1 (by assumption), policy_slot _ _ _ _ hk.2.1
               (by assumption), family_slot _ _ _ hvec _ hk.2.2 (by assumption)⟩)

end AnonRpcTor.Proofs.Dir
