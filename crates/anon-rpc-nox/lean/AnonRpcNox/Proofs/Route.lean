import AnonRpcNox.Proofs.Abi
open Aeneas Aeneas.Std Result ControlFlow

/-!
Route choice. A hop of a layer is drawn from the directory members that are eligible, sit in
that layer, and suit it: an exit runs tunnels and an entry has an ingress host. A member that
the avoid list holds is passed over while another member qualifies.
-/

namespace AnonRpcNox.Route
open anon_rpc_nox

/-- A member address. -/
abbrev Addr : Type := Std.Array Std.U8 20#usize

theorem allM_ok {α : Type} (f : α → Result Bool) (g : α → Bool) (hf : ∀ x, f x = ok (g x))
    (l : List α) : List.allM f l = ok (l.all g) := by
  induction l with
  | nil => rfl
  | cons x t ih => cases hg : g x <;> simp [List.allM, hf, hg, ih] <;> rfl

theorem anyM_ok {α : Type} (f : α → Result Bool) (g : α → Bool) (hf : ∀ x, f x = ok (g x))
    (l : List α) : List.anyM f l = ok (l.any g) := by
  induction l with
  | nil => rfl
  | cons x t ih => cases hg : g x <;> simp [List.anyM, hf, hg, ih] <;> rfl

theorem zip_all_eq (a b : List Std.U8) (h : a.length = b.length) :
    ((List.zip a b).all fun p => decide (p.1 = p.2)) = decide (a = b) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x t ih =>
    cases b with
    | nil => simp at h
    | cons y u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [ih u h]

theorem array_eq (a b : Std.Array Std.U8 20#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hl : a.val.length = b.val.length := by simp [a.property, b.property]
  have hlen : a.length = b.length := by simp [Std.Array.length, a.property, b.property]
  rw [if_pos hlen]
  refine (allM_ok _ (fun p => decide (p.1 = p.2)) ?_ _).trans ?_
  · intro p
    by_cases h : p.1 = p.2 <;> simp [h, liftFun2]
  · rw [zip_all_eq _ _ hl]
    congr 2
    exact propext ⟨fun h => Std.Array.ext _ _ h, fun h => h ▸ rfl⟩

theorem anyM_eq (y : Addr) (l : List Addr) :
    List.anyM ((Array.Insts.CoreCmpPartialEqArray 20#usize core.cmp.PartialEqU8).eq y) l =
      ok (decide (y ∈ l)) := by
  refine (anyM_ok _ (fun x => decide (y = x)) (fun x => array_eq y x) l).trans ?_
  congr 1
  induction l <;> simp_all

/-- The avoid list holds an address exactly when it is one of its entries. -/
theorem contains_eq (avoid : route.Avoid) (a : Addr) :
    route.Avoid.contains avoid a = ok (decide (a ∈ avoid.addresses.val)) := by
  unfold route.Avoid.contains core.slice.Slice.contains
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  exact anyM_eq a avoid.addresses.val

theorem layer_vals : topology.LAYER_EXIT = 2#u8 ∧ topology.LAYER_ENTRY = 0#u8 ∧
    topology.LAYER_MIX = 1#u8 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold topology.LAYER_EXIT; rfl
  · unfold topology.LAYER_ENTRY; rfl
  · unfold topology.LAYER_MIX; rfl

/-- The member suits the layer: eligible, in the layer, a tunnel exit for the exit layer, and
with an ingress host for the entry layer. -/
def Suits (n : directory.Node) (layer : Std.U8) : Prop :=
  n.eligible = true ∧ n.member.layer = layer ∧
  (layer = 2#u8 → n.member.tunnel = true) ∧
  (layer = 0#u8 → ∃ s, alloc.string.String.as_bytes n.member.ingress_url = ok s ∧
    (httpsHostOf s).isSome = true)

/-- A member's URL is a Rust `String`, so its octets fit a `usize`. -/
def Fits (n : directory.Node) : Prop := (stringOctets n.member.ingress_url).length ≤ Std.Usize.max

theorem usable_spec (n : directory.Node) (layer : Std.U8) (hf : Fits n) :
    route.usable n layer ⦃ b => b = true ↔ Suits n layer ⦄ := by
  obtain ⟨hx, he, -⟩ := layer_vals
  unfold route.usable topology.Member.ingress_host topology.https_host
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [hx, he]
  simp only [Suits]
  split
  · split
    · split
      · split
        · rename_i h1 h2 h3 h4
          simp_all
        · rename_i h1 h2 h3 h4
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h4
          unfold alloc.string.String.as_bytes
          split
          · rename_i hle
            apply WP.spec_bind (Pₘ := fun o => o = httpsHostOf (Slice.from _ hle))
            · exact WP.spec_bind (Pₘ := fun s => s = Slice.from _ hle) ((WP.spec_ok _).mpr rfl)
                (fun s hs => (WP.spec_ok _).mpr (by rw [hs]))
            · rintro o rfl
              simp only [WP.spec_ok, core.option.Option.is_some]
              simp_all
              done
          · unfold Fits at hf; omega
      · split
        · split
          · simp_all
          · rename_i h1 h2 h3 h4 h5
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h3 h5
            subst h5; simp at h3
        · simp_all
    · simp_all
  · simp_all

/-- Member `c` of the directory may serve the layer and is not on the avoid list. -/
def Good (nodes : Slice directory.Node) (layer : Std.U8) (avoid : List Addr) (c : Nat) : Prop :=
  ∃ n, nodes.val[c]? = some n ∧ Suits n layer ∧ n.member.address ∉ avoid

theorem pick_loop_spec (nodes : Slice directory.Node) (layer : Std.U8) (avoid : route.Avoid)
    (hf : ∀ n ∈ nodes.val, Fits n) (choices : alloc.vec.Vec Std.Usize) («at» : Std.Usize)
    (h1 : ∀ c ∈ choices.val, c.val < «at».val ∧ Good nodes layer avoid.addresses.val c.val)
    (h2 : ∀ c : Std.Usize, c.val < «at».val → Good nodes layer avoid.addresses.val c.val →
      c ∈ choices.val)
    (h3 : choices.val.length ≤ «at».val) (h4 : «at».val ≤ nodes.length) :
    route.pick_loop nodes layer avoid choices «at» ⦃ r =>
      (∀ c : Std.Usize, c ∈ r.val ↔ Good nodes layer avoid.addresses.val c.val) ∧
      r.val.length ≤ nodes.length ⦄ := by
  unfold route.pick_loop
  apply loop.spec_decr_nat
    (fun x : alloc.vec.Vec Std.Usize × Std.Usize => nodes.length - x.2.val)
    (fun x => (∀ c ∈ x.1.val, c.val < x.2.val ∧ Good nodes layer avoid.addresses.val c.val) ∧
      (∀ c : Std.Usize, c.val < x.2.val → Good nodes layer avoid.addresses.val c.val →
        c ∈ x.1.val) ∧ x.1.val.length ≤ x.2.val ∧ x.2.val ≤ nodes.length)
  · rintro ⟨ch, a⟩ ⟨i1, i2, i3, i4⟩
    simp only at i1 i2 i3 i4
    dsimp only
    unfold route.pick_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : a.val < nodes.length := by simpa using hlt
      rw [Basic.get_usize, _root_.dite_cond_eq_true (by simp [hlt'])]
      simp only [bind_ok, Std.bind_assoc]
      have hn : nodes.val[a.val]'hlt' ∈ nodes.val := List.getElem_mem hlt'
      have hu := usable_spec _ layer (hf _ hn)
      refine WP.spec_bind hu (fun b hb => ?_)
      rw [contains_eq]
      have hgood : ∀ c : Std.Usize, c.val = a.val →
          (Good nodes layer avoid.addresses.val c.val ↔
            (b = true ∧ (nodes.val[a.val]'hlt').member.address ∉ avoid.addresses.val)) := by
        intro c hc
        simp only [Good, hc, List.getElem?_eq_getElem hlt', Option.some.injEq, exists_eq_left', hb]
      have hb1 : ∀ c : Std.Usize, c.val < a.val + 1 → c.val ≠ a.val → c.val < a.val := by
        intro c h h'; omega
      by_cases hbt : b = true
      · by_cases hm : (nodes.val[a.val]'hlt').member.address ∈ avoid.addresses.val
        · simp only [hbt, hm, decide_true, if_true, bind_ok]
          step
          refine ⟨fun c hc => ⟨by have := (i1 c hc).1; omega, (i1 c hc).2⟩,
            fun c hc hg => ?_, by omega, by omega, by omega⟩
          by_cases hca : c.val = a.val
          · exact absurd hm ((hgood c hca).mp hg).2
          · exact i2 c (hb1 c (by omega) hca) hg
        · simp only [hbt, hm, decide_false, if_true, Bool.false_eq_true, ite_false, bind_ok]
          step
          step
          refine ⟨fun c hc => ?_, fun c hc hg => ?_, by simp_all, by omega, by omega⟩
          · simp only [*, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact ⟨by have := (i1 c hc).1; omega, (i1 c hc).2⟩
            · exact ⟨by omega, (hgood _ rfl).mpr ⟨hbt, hm⟩⟩
          · simp only [*, List.mem_append, List.mem_singleton]
            by_cases hca : c.val = a.val
            · right; exact UScalar.eq_of_val_eq hca
            · left; exact i2 c (hb1 c (by omega) hca) hg
      · simp only [hbt, Bool.false_eq_true, ite_false, bind_ok]
        step
        refine ⟨fun c hc => ⟨by have := (i1 c hc).1; omega, (i1 c hc).2⟩,
          fun c hc hg => ?_, by omega, by omega, by omega⟩
        by_cases hca : c.val = a.val
        · exact absurd ((hgood c hca).mp hg).1 hbt
        · exact i2 c (hb1 c (by omega) hca) hg
    · rename_i hge
      have hge' : a.val = nodes.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨fun c => ⟨fun hc => (i1 c hc).2, fun hg => ?_⟩, by scalar_tac⟩
      have : c.val < nodes.length := by
        obtain ⟨n, hn, -⟩ := hg
        have := (List.getElem?_eq_some_iff.mp hn).1; simpa [Slice.length] using this
      exact i2 c (by omega) hg
  · exact ⟨h1, h2, h3, h4⟩

theorem u64_of_usize (i : Std.Usize) :
    ∃ k : Std.U64, k.val = i.val ∧
      U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i = ok (.Ok k) := by
  have h64 := Basic.usize_lt_64 i
  have hb : i.val ≤ UScalar.max UScalarTy.U64 := by
    scalar_tac
  have hb' : i.val ≤ U64.max := by
    scalar_tac
  refine ⟨UScalar.cast UScalarTy.U64 i, ?_, ?_⟩
  · simp only [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    rw [show (2 : Nat) ^ UScalarTy.U64.numBits = 18446744073709551616 from rfl]; omega
  · simp [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar, hb, hb']

theorem below_spec (g : rng.Drbg) (bound : Std.U64) (h : bound.val ≠ 0) :
    rng.Drbg.below g bound ⦃ v _ => v.val < bound.val ⦄ := by
  unfold rng.Drbg.below
  step*

theorem good_lt {nodes : Slice directory.Node} {layer : Std.U8} {avoid : List Addr} {c : Nat}
    (h : Good nodes layer avoid c) : c < nodes.length := by
  obtain ⟨n, hn, -⟩ := h
  have := (List.getElem?_eq_some_iff.mp hn).1
  simpa [Slice.length] using this

/-- A pick is a good member, and there is no pick only when no member is good. -/
theorem pick_spec (nodes : Slice directory.Node) (layer : Std.U8) (avoid : route.Avoid)
    (random : rng.Drbg) (hf : ∀ n ∈ nodes.val, Fits n) :
    route.pick nodes layer avoid random ⦃ o _ =>
      (∀ i, o = some i → Good nodes layer avoid.addresses.val i.val) ∧
      (o = none → ∀ c, ¬ Good nodes layer avoid.addresses.val c) ⦄ := by
  unfold route.pick
  apply WP.spec_bind (pick_loop_spec nodes layer avoid hf (alloc.vec.Vec.new Std.Usize) 0#usize
    (by simp) (by intro c hc; simp at hc) (by simp) (by simp))
  rintro ch ⟨hch, hlen⟩
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  split
  · rename_i he
    have h0 : ch.val = [] := by simpa using he
    apply (WP.spec_ok _).mpr
    refine ⟨by simp, fun _ c hg => ?_⟩
    have hc := good_lt hg
    have hu := (hch (Std.Usize.ofNatCore c (by scalar_tac))).mpr
      hg
    rw [h0] at hu
    simp at hu
  · rename_i hne
    have hpos : 0 < ch.val.length := by
      have : ch.val.length ≠ 0 := by simpa using hne
      omega
    obtain ⟨k, hk, hk'⟩ := u64_of_usize (alloc.vec.Vec.len ch)
    rw [hk']
    rw [bind_ok, show core.result.Result.ok (.Ok k : core.result.Result Std.U64
        core.num.error.TryFromIntError) = ok (some k) from rfl, bind_ok,
      show core.option.Option.Insts.CoreOpsTry_traitTry.branch (some k) = ok (.Continue k) from rfl,
      bind_ok]
    dsimp only
    have hbel := below_spec random k (by scalar_tac)
    step with hbel
    have hvl : i1.val ≤ Std.Usize.max := by
      have := Basic.usize_max_ge; have : i1.val < ch.val.length := by simp_all
      scalar_tac
    obtain ⟨u, hu, hu'⟩ := Basic.usize_of_u64_ex i1 hvl
    rw [hu', bind_ok, show core.result.Result.ok (.Ok u : core.result.Result Std.Usize
        core.num.error.TryFromIntError) = ok (some u) from rfl, bind_ok,
      show core.option.Option.Insts.CoreOpsTry_traitTry.branch (some u) = ok (.Continue u) from rfl,
      bind_ok]
    dsimp only
    rw [Basic.get_usize]
    have hul : u.val < ch.deref.length := by
      simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val]; scalar_tac
    rw [_root_.dite_cond_eq_true (eq_true hul), bind_ok]
    dsimp only
    apply (WP.spec_ok _).mpr
    refine ⟨fun i hi => ?_, fun h => by simp at h⟩
    simp only [Option.some.injEq] at hi
    subst hi
    exact (hch _).mp (by simp [alloc.vec.Vec.deref])

theorem good_mono {nodes : Slice directory.Node} {layer : Std.U8} {avoid : List Addr} {c : Nat}
    (h : Good nodes layer avoid c) : Good nodes layer [] c := by
  obtain ⟨n, hn, hs, -⟩ := h
  exact ⟨n, hn, hs, by simp⟩

/-- The hop a layer gets: a member that may serve it, off the avoid list unless every member
that may serve it is on the list. No hop comes back only when no member may serve the layer. -/
def Chosen (nodes : Slice directory.Node) (layer : Std.U8) (avoid : List Addr) (o : Option Std.Usize) :
    Prop :=
  (∀ i, o = some i → Good nodes layer [] i.val ∧
    (Good nodes layer avoid i.val ∨ ∀ c, ¬ Good nodes layer avoid c)) ∧
  (o = none → ∀ c, ¬ Good nodes layer [] c)

theorem pick_or_any_spec (nodes : Slice directory.Node) (layer : Std.U8) (avoid : route.Avoid)
    (random : rng.Drbg) (hf : ∀ n ∈ nodes.val, Fits n) :
    route.pick_or_any nodes layer avoid random ⦃ o _ =>
      Chosen nodes layer avoid.addresses.val o ⦄ := by
  unfold route.pick_or_any
  have h1 := pick_spec nodes layer avoid random hf
  step with h1
  rcases o with _ | i
  · dsimp only
    unfold route.Avoid.Insts.CoreDefaultDefault.default
    rw [show alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.Array Std.U8 20#usize) =
        ok (alloc.vec.Vec.new (Std.Array Std.U8 20#usize)) from rfl, bind_ok, bind_ok]
    have hnone := o_post1 rfl
    apply WP.spec_mono (pick_spec nodes layer _ random1 hf)
    rintro ⟨o', g'⟩ ⟨ha, hb⟩
    refine ⟨fun j hj => ⟨ha j hj, Or.inr hnone⟩, fun h c hc => hb h c ?_⟩
    simpa using hc
  · dsimp only
    apply (WP.spec_ok _).mpr
    refine ⟨fun j hj => ?_, fun h => by simp at h⟩
    simp only [Option.some.injEq] at hj
    subst hj
    exact ⟨good_mono (o_post _ rfl), Or.inl (o_post _ rfl)⟩

/-- A layer hop as `Chosen` gives it, when there is one. -/
def Hop (nodes : Slice directory.Node) (layer : Std.U8) (avoid : List Addr) (i : Std.Usize) : Prop :=
  Good nodes layer [] i.val ∧ (Good nodes layer avoid i.val ∨ ∀ c, ¬ Good nodes layer avoid c)

/-- The exit is a member that runs tunnels in the exit layer, off the avoid list unless every
such member is on it; the choice fails only when there is no such member at all. -/
theorem choose_exit_spec (nodes : Slice directory.Node) (avoid : route.Avoid) (random : rng.Drbg)
    (hf : ∀ n ∈ nodes.val, Fits n) :
    route.choose_exit nodes avoid random ⦃ r _ =>
      (∀ i, r = .Ok i → Hop nodes 2#u8 avoid.addresses.val i) ∧
      (∀ e, r = .Err e → ∀ c, ¬ Good nodes 2#u8 [] c) ⦄ := by
  obtain ⟨hx, -, -⟩ := layer_vals
  unfold route.choose_exit
  rw [hx]
  have h := pick_or_any_spec nodes 2#u8 avoid random hf
  step with h
  simp only [kind.Error.new, bind_ok, core.option.Option.ok_or]
  rcases o with _ | i
  · simp only [bind_ok]
    apply (WP.spec_ok _).mpr
    exact ⟨fun _ h => by simp at h, fun _ _ => o_post.2 rfl⟩
  · simp only [bind_ok]
    apply (WP.spec_ok _).mpr
    refine ⟨fun j hj => ?_, fun _ h => by simp at h⟩
    simp only [core.result.Result.Ok.injEq] at hj
    subst hj
    exact o_post.1 _ rfl

/-- A gateway route keeps the exit it was given; its entry is an entry gateway with an ingress
host and its mixes are mixes, each off the avoid list unless every candidate is on it; the
return mix may repeat the outbound mix. -/
theorem choose_gateway_spec (nodes : Slice directory.Node) (exit : Std.Usize) (avoid : route.Avoid)
    (random : rng.Drbg) (hf : ∀ n ∈ nodes.val, Fits n) :
    route.choose_gateway nodes exit avoid random ⦃ r _ =>
      ∀ rt, r = .Ok rt → rt.exit = exit ∧ Hop nodes 0#u8 avoid.addresses.val rt.entry ∧
        Hop nodes 1#u8 avoid.addresses.val rt.mix ∧
        (rt.mix_back = rt.mix ∨ Hop nodes 1#u8 avoid.addresses.val rt.mix_back) ⦄ := by
  obtain ⟨-, he, hm⟩ := layer_vals
  unfold route.choose_gateway
  rw [he, hm]
  have h0 := pick_or_any_spec nodes 0#u8 avoid random hf
  step with h0
  simp only [kind.Error.new, bind_ok, core.option.Option.ok_or]
  rcases o with _ | e
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]
  dsimp only
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have h1 := pick_or_any_spec nodes 1#u8 avoid random1 hf
  step with h1
  rcases o1 with _ | m
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have h2 := pick_or_any_spec nodes 1#u8 avoid random2 hf
  step with h2
  have hmix := o1_post.1 m rfl
  have hent := o_post.1 e rfl
  rcases o2 with _ | mb
  · simp only [lift, core.option.Option.unwrap_or, bind_ok]
    apply (WP.spec_ok _).mpr
    intro rt hrt
    simp only [core.result.Result.Ok.injEq] at hrt
    subst hrt
    exact ⟨rfl, hent, hmix, Or.inl rfl⟩
  · simp only [lift, core.option.Option.unwrap_or, bind_ok]
    apply (WP.spec_ok _).mpr
    intro rt hrt
    simp only [core.result.Result.Ok.injEq] at hrt
    subst hrt
    exact ⟨rfl, hent, hmix, Or.inr (o2_post.1 mb rfl)⟩

end AnonRpcNox.Route