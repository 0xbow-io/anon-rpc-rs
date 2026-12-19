import TlsClient.Proofs.ExtensionData

/-!
# An extension block (RFC 9846 section 4.3)

`decode_extension` and `decode_extensions` against `Tls.Spec.decodeExtension` and
`decodeExtensions`. A block of more than `MAX_EXTENSIONS` extensions is the client's own refusal:
the theorem says that it happens only when the specification reads more than 32.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.MessageP

open TlsClient.RecordP (errAlert)
open TlsClient.CodecP
open Tls.Spec (Decoder DecodeError Cursor ExtensionValue)

/-- The refusal of a block longer than the client's array. -/
def TooMany (e : error.Error) : Prop := e = .Bound .UnsupportedExtension .Extensions

theorem hasDuplicate_snoc (x : Nat) : ∀ xs : List Nat,
    Tls.Spec.hasDuplicate (xs ++ [x]) = (Tls.Spec.hasDuplicate xs || xs.contains x)
  | [] => rfl
  | y :: ys => by
    have hc : (ys ++ [x]).contains y = (ys.contains y || decide (y = x)) := by simp
    rw [List.cons_append, Tls.Spec.hasDuplicate, Tls.Spec.hasDuplicate, hasDuplicate_snoc x ys, hc,
      List.contains_cons]
    by_cases h : y = x
    · subst h; simp
    · have h' : (x == y) = false := by simpa using fun e => h e.symm
      rw [h']; simp [h, Bool.or_assoc]

theorem find_isSome (t : Nat) (vs : List ExtensionValue) :
    (Tls.Spec.findExtension t vs).isSome = (vs.map (·.type)).contains t := by
  unfold Tls.Spec.findExtension
  rw [Bool.eq_iff_iff]
  simp [List.find?_isSome]

/-- `decodeExtension` from its parts. -/
theorem extension_run (k : Tls.Spec.MessageKind) (c : Cursor) :
    StateT.run (Tls.Spec.decodeExtension k) c =
      match StateT.run Decoder.u16 c with
      | .error e => .error e
      | .ok (t, c1) =>
        match StateT.run (Decoder.vector 0 65535) c1 with
        | .error e => .error e
        | .ok (data, c2) =>
          if (Tls.Spec.allowedIn t).map (fun ks => ks.contains k) = some false then .error .illegal
          else match Decoder.run (Tls.Spec.decodeExtensionData k t) data with
            | .ok v => .ok (v, c2)
            | .error e => .error e := by
  unfold Tls.Spec.decodeExtension
  rw [run_bind]
  cases StateT.run Decoder.u16 c with
  | error e => rfl
  | ok p =>
    obtain ⟨t, c1⟩ := p
    simp only
    rw [run_bind, show (2 ^ 16 - 1 : Nat) = 65535 from rfl]
    cases StateT.run (Decoder.vector 0 65535) c1 with
    | error e => rfl
    | ok p =>
      obtain ⟨data, c2⟩ := p
      simp only
      cases Tls.Spec.allowedIn t with
      | none =>
        simp only [Option.map_none, reduceCtorEq, ite_false]
        rw [run_within]; cases Decoder.run (Tls.Spec.decodeExtensionData k t) data <;> rfl
      | some ks =>
        simp only [Option.map_some, Option.some.injEq]
        rw [run_bind, run_require]
        cases ks.contains k with
        | false => rfl
        | true =>
          simp only [ite_true, Bool.true_eq_false, ite_false]
          rw [run_within]; cases Decoder.run (Tls.Spec.decodeExtensionData k t) data <;> rfl

/-- `decode_extension`: one entry of the block `out.block`, appended to the table `out`. -/
theorem decode_extension_spec (br : codec.Reader) (k : messages.MessageKind)
    (out : messages.Extensions) (vs : List ExtensionValue) (hk : k ≠ .ClientHello) (hw : Wf br)
    (hblock : out.block = br.input) (h : Holds (kindOf k) out vs) :
    messages.decode_extension br k out ⦃ p =>
      match p with
      | (.Ok again, br', out') => ∃ v,
          StateT.run (Tls.Spec.decodeExtension (kindOf k)) (cur br) = .ok (v, cur br') ∧
          br'.input = br.input ∧ Wf br' ∧ br.pos.val < br'.pos.val ∧ out'.block = br.input ∧
          Holds (kindOf k) out' (vs ++ [v]) ∧ again = (vs.map (·.type)).contains v.type
      | (.Err e, _, _) =>
          (∃ de, StateT.run (Tls.Spec.decodeExtension (kindOf k)) (cur br) = .error de ∧
            errAlert e = some de.alert) ∨
          (TooMany e ∧ vs.length = 32 ∧ ∃ v c,
            StateT.run (Tls.Spec.decodeExtension (kindOf k)) (cur br) = .ok (v, c) ∧
            left c < left (cur br)) ⦄ := by
  have hk' : kindOf k ≠ .clientHello := by cases k <;> simp_all [kindOf]
  unfold messages.decode_extension
  apply WP.spec_bind (u16_spec br hw)
  rintro ⟨r, br1⟩ h1
  cases r with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h1
    question
    exact Or.inl ⟨de, by rw [extension_run, hrun], he⟩
  | Ok t =>
    obtain ⟨t', hrun1, ht, hin1, hw1⟩ := h1
    subst ht
    question
    apply WP.spec_bind (vector_reads br1 2#usize 0#usize 65535#usize 0 65535 hw1 rfl rfl rfl)
    rintro ⟨r1, br2⟩ h2
    cases r1 with
    | Err e =>
      obtain ⟨de, hrun2, he⟩ := h2
      question
      exact Or.inl ⟨de, by rw [extension_run, hrun1]; simp only [hrun2], he⟩
    | Ok data =>
      obtain ⟨b, hrun2, hb, hin2, hw2⟩ := h2
      subst hb
      obtain ⟨_, hp1, _⟩ := uint_pos (w := 2) hrun1
      obtain ⟨_, hp2, hp2le, hbe, _, _⟩ := vector_pos hrun2
      have hlw : Tls.Spec.lengthWidth 65535 = 2 := rfl
      simp only [cur, bs_size, hlw] at hp1 hp2 hp2le hbe
      have hrunE := extension_run (kindOf k) (cur br)
      rw [hrun1] at hrunE
      simp only [hrun2] at hrunE
      question
      step with allowed_in_spec t k as ⟨o, ho⟩
      rw [← ho] at hrunE
      have hoeq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool o
          (some false) = ok (decide (o = some false)) := by
        cases o with
        | none => rfl
        | some x => cases x <;> rfl
      rw [hoeq]
      simp only [bind_ok]
      by_cases hof : o = some false
      · simp only [hof, decide_true, ite_true, error.Error.illegal, bind_ok, WP.spec_ok]
        exact Or.inl ⟨.illegal, by rw [hrunE]; simp [hof], rfl⟩
      · simp only [hof, decide_false, Bool.false_eq_true, ite_false] at hrunE ⊢
        apply WP.spec_bind (check_extension_data_spec k t data hk)
        intro r2 h3
        cases r2 with
        | Err e =>
          obtain ⟨de, hrun3, he⟩ := h3
          question
          exact Or.inl ⟨de, by rw [hrunE, hrun3], he⟩
        | Ok u =>
          obtain ⟨v, hrun3, _⟩ := h3
          have hty := data_type hk' hrun3
          rw [hrun3] at hrunE
          simp only at hrunE
          question
          step with find_spec (kindOf k) out vs h t as ⟨o1, ho1⟩
          have hsome : core.option.Option.is_some o1 = (vs.map (·.type)).contains t.val := by
            rw [← find_isSome]
            cases hf : Tls.Spec.findExtension t.val vs with
            | none => rw [hf] at ho1; rw [ho1]; rfl
            | some w => rw [hf] at ho1; obtain ⟨s, hs, _⟩ := ho1; rw [hs]; rfl
          have hMAX : messages.MAX_EXTENSIONS.val = 32 := by simp [messages.MAX_EXTENSIONS]
          have hlen := h.len
          have hbound := h.bound
          split
          · rename_i hfull
            simp only [WP.spec_ok]
            refine Or.inr ⟨rfl, by rw [← hlen, hfull, hMAX], v, cur br2, hrunE, ?_⟩
            rw [left_cur, left_cur, hin2, hin1]
            unfold Wf at hw hw1 hw2; rw [hin2, hin1] at hw2
            omega
          · rename_i hnfull
            have hlt : out.len.val < 32 := by
              have : out.len.val ≠ 32 := fun he => hnfull (UScalar.val_eq_imp _ _ (by rw [he, hMAX]))
              omega
            simp only [codec.Reader.position, bind_ok]
            step as ⟨i2, hi2⟩
            simp only [Slice.len_val, Slice.length] at hi2
            step as ⟨a, ha⟩
            step as ⟨i4, hi4⟩
            refine ⟨v, hrunE, hin2.trans hin1, hw2, by omega, hblock, ?_, by rw [hty]; exact hsome⟩
            constructor
            · simp only [List.length_append, List.length_singleton]; omega
            · simp only; omega
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hi' : i < vs.length
              · obtain ⟨x, hx, hxk, hxl, hxr⟩ := h.item i hi'
                refine ⟨x, ?_, ?_⟩
                · rw [ha, Array.set_val_eq, List.getElem?_set_ne (by omega)]; exact hx
                · rw [List.getElem_append_left hi']; exact ⟨hxk, hxl, hxr⟩
              · have hie : i = vs.length := by omega
                subst hie
                refine ⟨_, by rw [ha, Array.set_val_eq, ← hlen, List.getElem?_set_self (by simp; omega)], ?_⟩
                have hg : (vs ++ [v])[vs.length]'(by simp) = v := by simp
                rw [hg]
                refine ⟨hty.symm, ?_, ?_⟩
                · rw [hblock]
                  show i2.val + data.val.length ≤ _
                  unfold Wf at hw2; rw [hin2, hin1] at hw2; omega
                · rw [hty]
                  have : bodyOf out.block { kind := t, start := i2, len := Slice.len data } =
                      bs data.val := by
                    rw [hbe]
                    show bs (out.block.val.slice i2.val (i2.val + data.val.length)) = _
                    rw [bs_slice, hblock, hi2, hin1]
                  rw [this]; exact hrun3

/-- `decodeExtensions` from its parts, in a message the server sends. -/
theorem extensions_run (k : Tls.Spec.MessageKind) (hk : k ≠ .clientHello) (floor ceiling : Nat)
    (c : Cursor) :
    StateT.run (Tls.Spec.decodeExtensions k floor ceiling) c =
      match StateT.run (Decoder.vector floor ceiling) c with
      | .error e => .error e
      | .ok (b, c1) =>
        match Decoder.run (Decoder.many (Tls.Spec.decodeExtension k)) b with
        | .error e => .error e
        | .ok vs =>
          if Tls.Spec.hasDuplicate (vs.map (·.type)) then .error .illegal else .ok (vs, c1) := by
  unfold Tls.Spec.decodeExtensions Decoder.vectorOf
  simp only [hk, ite_false]
  rw [run_bind, run_bind]
  cases StateT.run (Decoder.vector floor ceiling) c with
  | error e => rfl
  | ok p =>
    obtain ⟨b, c1⟩ := p
    simp only
    rw [run_within]
    cases Decoder.run (Decoder.many (Tls.Spec.decodeExtension k)) b with
    | error e => rfl
    | ok vs =>
      simp only
      rw [run_bind, run_require]
      cases Tls.Spec.hasDuplicate (vs.map (·.type)) <;> rfl

/-- An extension block ends after its start and within the buffer. -/
theorem extensions_pos {k : Tls.Spec.MessageKind} (hk : k ≠ .clientHello) {floor ceiling : Nat}
    {c c' : Cursor} {vs : List ExtensionValue}
    (h : StateT.run (Tls.Spec.decodeExtensions k floor ceiling) c = .ok (vs, c')) :
    c'.buf = c.buf ∧ c.pos ≤ c'.pos ∧ c'.pos ≤ c.buf.size := by
  rw [extensions_run _ hk] at h
  cases hv : StateT.run (Decoder.vector floor ceiling) c with
  | error e => rw [hv] at h; simp at h
  | ok p =>
    obtain ⟨b, c1⟩ := p
    obtain ⟨hb, hp, hle, _⟩ := vector_pos hv
    rw [hv] at h
    simp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact ⟨hb, by omega, hle⟩

/-- `decode_extensions`: section 4.3's extension block. -/
theorem decode_extensions_spec (r : codec.Reader) (k : messages.MessageKind)
    (min max : Std.Usize) (floor ceiling : Nat) (hk : k ≠ .ClientHello) (hw : Wf r)
    (hf : min.val = floor) (hc : max.val = ceiling) (hwidth : 2 = Tls.Spec.lengthWidth ceiling) :
    messages.decode_extensions r k min max ⦃ p =>
      Out TooMany (fun _ vs => 32 < vs.length) (Holds (kindOf k))
        (StateT.run (Tls.Spec.decodeExtensions (kindOf k) floor ceiling) (cur r)) r.input p ⦄ := by
  have hk' : kindOf k ≠ .clientHello := by cases k <;> simp_all [kindOf]
  rw [extensions_run _ hk']
  unfold messages.decode_extensions
  apply WP.spec_bind (vector_reads r 2#usize min max floor ceiling hw hf hc (by simpa using hwidth))
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question
    exact Or.inl ⟨de, by rw [hrun], he⟩
  | Ok val =>
    obtain ⟨b, hrun, hb, hin, hwf⟩ := h
    subst hb
    question
    rw [hrun, new_eq]
    simp only [bind_ok]
    unfold messages.decode_extensions_loop
    have hz : Holds (kindOf k)
        { block := val, items := Array.repeat 32#usize { kind := 0#u16, start := 0#usize, len := 0#usize }, len := 0#usize } [] :=
      ⟨rfl, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    apply WP.spec_bind (many_loop (Tls.Spec.decodeExtension (kindOf k)) _ (fun s => s.1)
      (fun s => s.2.2.2)
      (fun s => (r2.input, r2.pos, s.2.1.block, s.2.1.items, s.2.1.len, s.2.2.1, s.2.2.2))
      (fun s xs => s.2.1.block = val ∧ Holds (kindOf k) s.2.1 xs ∧
        s.2.2.1 = Tls.Spec.hasDuplicate (xs.map (·.type)))
      TooMany (fun _ vs => 32 < vs.length) (start val, _, false, none) ?_ ?_ rfl (start_wf _)
      ⟨rfl, hz, rfl⟩)
    · rintro ⟨s, i, s1, a1, i1, repeated, failed⟩ ⟨⟨br, out, rep, fl⟩, heq, h⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      simp only [uncurry_apply_pair]
      have hstart : cur (start val) = ⟨bs val.val, 0⟩ := rfl
      simp only [hstart] at h
      cases failed with
      | some e =>
        simp only [WP.spec_ok] at h ⊢
        rcases h with ⟨de, hrunL, he⟩ | ⟨hT, hQ⟩
        · exact Or.inl ⟨de, by rw [decoder_run, hrunL], he⟩
        · refine Or.inr ⟨hT, fun vs c hvs => ?_⟩
          rw [decoder_run] at hvs
          cases hm : StateT.run (Decoder.many (Tls.Spec.decodeExtension (kindOf k))) ⟨bs val.val, 0⟩ with
          | error e => rw [hm] at hvs; simp at hvs
          | ok p =>
            obtain ⟨ys, c'⟩ := p
            rw [hm] at hvs
            have hlen := hQ ys c' hm
            simp only at hvs
            split at hvs
            · simp at hvs
            · rename_i heq
              split at heq
              · simp only [Except.ok.injEq] at heq
                subst heq
                split at hvs
                · simp at hvs
                · simp only [Except.ok.injEq, Prod.mk.injEq] at hvs; rw [← hvs.1]; exact hlen
              · simp at heq
      | none =>
        simp only at h ⊢
        obtain ⟨xs, hrunL, hinL, hposL, hbl, hH, hrep⟩ := h
        have hall : Decoder.run (Decoder.many (Tls.Spec.decodeExtension (kindOf k))) (bs val.val) =
            .ok xs := by
          rw [decoder_run, hrunL]
          have : (cur br).pos = (bs val.val).size := by
            have hin' : br.input = val := hinL
            simp only [cur, bs_size]; rw [hposL, hin']
          simp only [this, ite_true]
        rw [hall]
        simp only
        subst hrep
        cases hd : Tls.Spec.hasDuplicate (xs.map (·.type)) with
        | true =>
          simp only [ite_true, error.Error.illegal, bind_ok, WP.spec_ok]
          exact Or.inl ⟨.illegal, rfl, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          exact ⟨xs, rfl, hH, hin, hwf⟩
    · rintro ⟨br, out, rep, fl⟩ h
      simp only [uncurry_apply_pair]
      unfold messages.decode_extensions_loop.body
      cases fl with
      | some e => simp
      | none =>
        have hp : br.pos.val = br.input.length := by simpa using h
        have hb : br.pos = Slice.len br.input := UScalar.val_eq_imp _ _ (by rw [hp]; simp)
        simp [codec.Reader.is_empty, hb]
    · rintro ⟨br, out, rep, fl⟩ xs hfl hwb hlt ⟨hbl, hH, hrep⟩ hinb
      simp only at hfl hwb hlt hbl hH hrep hinb
      subst hfl
      simp only [uncurry_apply_pair]
      unfold messages.decode_extensions_loop.body
      have hb : br.pos ≠ Slice.len br.input := by
        intro hb; rw [hb] at hlt; simp at hlt
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true, codec.Reader.is_empty,
        hb, decide_false, bind_ok, Bool.false_eq_true, ite_false]
      have hblk : out.block = br.input := by rw [hbl, hinb]; rfl
      apply WP.spec_bind (decode_extension_spec br k out xs hk hwb hblk hH)
      rintro ⟨r1, br1, out1⟩ h
      simp only [uncurry_apply_pair]
      cases r1 with
      | Err e =>
        simp only [WP.spec_ok]
        refine ⟨_, rfl, ?_⟩
        simp only at h ⊢
        rcases h with h | ⟨hT, hlen, v, c, hrunE, hl⟩
        · exact Or.inl h
        · refine Or.inr ⟨hT, fun v' c' hv => ?_⟩
          rw [hrunE] at hv
          simp only [Except.ok.injEq, Prod.mk.injEq] at hv
          exact ⟨by rw [← hv.2]; exact hl, fun ys => by simp [hlen]⟩
      | Ok again =>
        obtain ⟨v, hrunE, hin1, hw1, hadv, hbl1, hH1, hag⟩ := h
        simp only [WP.spec_ok]
        refine ⟨_, rfl, v, hrunE, hin1, hw1, hadv, ?_, hH1, ?_⟩
        · simp only; rw [hbl1, hinb]; rfl
        · simp only [List.map_append, List.map_singleton, hasDuplicate_snoc, hrep, hag]

end TlsClient.MessageP
