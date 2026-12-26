import X509Verify.Proofs.Consistency

/-!
# Cosigned subtrees (draft-ietf-plants-merkle-tree-certs-09 §5.3.1)

`Message` is the octets pushed into a fixed buffer. A trust anchor ID has at most 32 octets, so
its dotted decimal form has at most 128, and every push has room.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

/-- The message holds `l`. -/
def Holds (m : mtc.Message) (l : Bytes) : Prop :=
  m.len.val = l.length ∧ l.length ≤ 580 ∧ bytes (m.octets.val.take m.len.val) = l

theorem holds_new : mtc.Message.new ⦃ m => Holds m [] ⦄ := by
  unfold mtc.Message.new Holds
  simp only [WP.spec_ok]
  exact ⟨rfl, Nat.zero_le _, rfl⟩

theorem push_spec {m : mtc.Message} {l : Bytes} (h : Holds m l) (b : Std.U8) (hl : l.length < 580) :
    mtc.Message.push m b ⦃ m' => Holds m' (l ++ [byte b]) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlen : m.octets.val.length = 580 := by simp
  unfold mtc.Message.push
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · show i.val = _; simp; omega
  · simp; omega
  · show bytes (a.val.take i.val) = _
    rw [ha, Array.set_val_eq, hi, ← h3, List.take_add_one, List.take_set_of_le (by omega)]
    simp [hlen, show m.len.val < 580 by omega]

theorem extend_spec {m : mtc.Message} {l : Bytes} (h : Holds m l) (d : Slice Std.U8)
    (hl : l.length + d.length ≤ 580) :
    mtc.Message.extend m d ⦃ m' => Holds m' (l ++ bytes d.val) ⦄ := by
  unfold mtc.Message.extend mtc.Message.extend_loop
  have hdl : d.val.length = d.length := rfl
  apply loop.spec_decr_nat (fun (x : mtc.Message × Std.Usize) => d.length - x.2.val)
    (fun x => x.2.val ≤ d.length ∧ Holds x.1 (l ++ bytes (d.val.take x.2.val)))
  · rintro ⟨m, i⟩ ⟨hi, hm⟩
    simp only at hi hm ⊢
    unfold mtc.Message.extend_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < d.length := by scalar_tac
      rw [index_usize_spec d i hlt', bind_ok]
      refine WP.spec_bind (push_spec hm _ (by simp; omega)) ?_
      intro m' hm'
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      have hg : d.val[i.val]? = some d.val[i.val]! := by
        rw [List.getElem?_eq_getElem (by omega), getElem!_pos d.val i.val (by omega)]
      rw [hi', List.take_add_one, bytes_append, ← List.append_assoc, hg]
      exact hm'
    · rename_i hge
      have : i.val = d.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, ← hdl, List.take_length] at hm
      exact hm
  · refine ⟨by simp, ?_⟩
    show Holds m (l ++ bytes (d.val.take 0))
    rw [List.take_zero, bytes_nil, List.append_nil]
    exact h

/-! ## Decimal digits -/

/-- A digit's ASCII octet. -/
def digit (n : Nat) : UInt8 := UInt8.ofNat (48 + n)

theorem decimal_eq (n : Nat) : decimal n = (Nat.toDigits 10 n).map fun c => UInt8.ofNat c.toNat := by
  unfold decimal ascii
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]

theorem digitChar_octet {n : Nat} (h : n < 10) : UInt8.ofNat n.digitChar.toNat = digit n := by
  interval_cases n <;> rfl

theorem decimal_small {n : Nat} (h : n < 10) : decimal n = [digit n] := by
  rw [decimal_eq, Nat.toDigits_of_lt_base h, List.map_singleton, digitChar_octet h]

theorem decimal_step {n : Nat} (h : 10 ≤ n) : decimal n = decimal (n / 10) ++ [digit (n % 10)] := by
  rw [decimal_eq, decimal_eq, Nat.toDigits_of_base_le (by decide) h, List.map_append,
    List.map_singleton, digitChar_octet (Nat.mod_lt _ (by decide))]

theorem decimal_length {n k : Nat} (hk : 0 < k) (h : n < 10 ^ k) : (decimal n).length ≤ k := by
  rw [decimal_eq, List.length_map]
  exact (Nat.length_toDigits_le_iff (by decide) hk).mpr h

theorem decimal_loop_spec (d : Array Std.U8 39#usize) (v : Std.U128) :
    mtc.Message.decimal_loop d v mtc.MAX_DECIMAL_DIGITS ⦃ r =>
      r.2.val ≤ 39 ∧ bytes (r.1.val.drop r.2.val) = decimal v.val ⦄ := by
  have h39 : mtc.MAX_DECIMAL_DIGITS.val = 39 := by unfold mtc.MAX_DECIMAL_DIGITS; rfl
  have hv : v.val < 10 ^ 39 := by
    have : v.val < 2 ^ 128 := v.hBounds
    have : (2 : Nat) ^ 128 < 10 ^ 39 := by norm_num
    omega
  unfold mtc.Message.decimal_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U8 39#usize × Std.U128 × Std.Usize) => x.2.2.val)
    (fun x => x.2.2.val ≤ 39 ∧ x.2.1.val < 10 ^ x.2.2.val ∧ (x.2.2.val = 39 ∨ x.2.1.val ≠ 0) ∧
      decimal x.2.1.val ++ bytes (x.1.val.drop x.2.2.val) = decimal v.val)
  · rintro ⟨d, n, s⟩ ⟨hs, hn, h0, he⟩
    simp only at hs hn h0 he ⊢
    unfold mtc.Message.decimal_loop.body
    have hdl : d.val.length = 39 := by simp
    have hpos : 0 < s.val := by
      rcases Nat.eq_zero_or_pos s.val with h | h
      · rw [h] at hn h0; simp at hn; omega
      · exact h
    rw [ite_eq_left (show s > 0#usize by scalar_tac)]
    step as ⟨s1, hs1⟩
    step as ⟨i, hi⟩
    have hi10 : i.val < 10 := by rw [hi]; exact Nat.mod_lt _ (by decide)
    simp only [lift, bind_ok]
    have hc : (UScalar.cast .U8 i).val = i.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨i2, hi2⟩
    have hb : byte i2 = digit (n.val % 10) := by
      rw [← UInt8.toNat_inj, byte_toNat, hi2, hc, digit, UInt8.toNat_ofNat', hi]
      simp; omega
    step as ⟨x, back, hx, hback⟩
    step as ⟨n1, hn1⟩
    have hdrop : bytes ((d.set s1 i2).val.drop s1.val) =
        digit (n.val % 10) :: bytes (d.val.drop s.val) := by
      rw [Array.set_val_eq, List.drop_eq_getElem_cons (by simp; omega), List.getElem_set_self,
        bytes_cons, hb, show s.val = s1.val + 1 by omega]
      congr 2
      rw [List.drop_set_of_lt (by omega)]
    split
    · rename_i hz
      have hz' : n.val / 10 = 0 := by rw [← hn1, hz]; rfl
      have hlt : n.val < 10 := by omega
      simp only [WP.spec_ok]
      refine ⟨by omega, ?_⟩
      rw [decimal_small hlt, List.singleton_append] at he
      rw [hback, hdrop, Nat.mod_eq_of_lt hlt, he]
    · rename_i hz
      have hz' : n.val / 10 ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by rw [hn1, h]; rfl))
      simp only [WP.spec_ok]
      refine ⟨by omega, ?_, Or.inr (by rw [hn1]; exact hz'), ?_, by omega⟩
      · rw [hn1]
        have : 10 ^ s.val = 10 ^ s1.val * 10 := by rw [← Nat.pow_succ]; congr 1; omega
        omega
      · rw [hback, hdrop, hn1, ← he, decimal_step (n := n.val) (by omega), List.append_assoc, List.singleton_append]
  · refine ⟨h39.le, by show v.val < 10 ^ mtc.MAX_DECIMAL_DIGITS.val; rw [h39]; exact hv,
      Or.inl h39, ?_⟩
    show decimal v.val ++ bytes (d.val.drop mtc.MAX_DECIMAL_DIGITS.val) = _
    rw [h39, List.drop_of_length_le (by simp), bytes_nil, List.append_nil]

theorem decimal_spec {m : mtc.Message} {l : Bytes} (h : Holds m l) (v : Std.U128)
    (hl : l.length + (decimal v.val).length ≤ 580) :
    mtc.Message.decimal m v ⦃ m' => Holds m' (l ++ decimal v.val) ⦄ := by
  unfold mtc.Message.decimal
  refine WP.spec_bind (decimal_loop_spec _ v) ?_
  rintro ⟨d, s⟩ ⟨hs, hd⟩
  simp only at hs hd ⊢
  have hdl : d.val.length = 39 := by simp
  unfold core.array.Array.index
  refine WP.spec_bind (Pₘ := fun x : Slice Std.U8 => x.val = d.val.drop s.val) ?_ ?_
  · simp only [core.ops.index.IndexSlice]
    refine WP.spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ (by simp; omega)) ?_
    intro x hx
    simpa using hx.1
  · intro x hx
    have : bytes x.val = decimal v.val := by rw [hx, hd]
    rw [← this] at hl ⊢
    refine extend_spec h x ?_
    have hx' : (bytes x.val).length = x.length := bytes_length _
    omega

/-! ## Dotted decimal -/

/-- Arcs in dotted decimal. -/
def dotted (arcs : List Nat) : Bytes := ((arcs.map decimal).intersperse [0x2e]).flatten

theorem dotted_snoc (pre : List Nat) (a : Nat) (h : pre ≠ []) :
    dotted (pre ++ [a]) = dotted pre ++ 0x2e :: decimal a := by
  induction pre with
  | nil => exact absurd rfl h
  | cons b rest ih =>
    cases rest with
    | nil => simp [dotted]
    | cons c rest =>
      have := ih (by simp)
      simp only [dotted, List.cons_append, List.map_cons, List.intersperse_cons₂,
        List.flatten_cons] at this ⊢
      rw [this]
      simp

theorem dotted_append_length (pre l : List Nat) :
    (dotted pre).length ≤ (dotted (pre ++ l)).length := by
  induction l generalizing pre with
  | nil => simp
  | cons a l ih =>
    have h1 := ih (pre ++ [a])
    rw [List.append_assoc, List.singleton_append] at h1
    refine Nat.le_trans ?_ h1
    by_cases hp : pre = []
    · subst hp; simp [dotted]
    · rw [dotted_snoc _ _ hp]; simp

/-- The octets of the arcs with a separator after each. -/
def spaced (l : List Nat) : Nat := (l.map fun a => (decimal a).length + 1).sum

theorem dotted_le_spaced (l : List Nat) : (dotted l).length ≤ spaced l := by
  induction l with
  | nil => simp [dotted]
  | cons a l ih =>
    cases l with
    | nil => simp [dotted, spaced]
    | cons b l =>
      simp only [dotted, spaced, List.map_cons, List.intersperse_cons₂, List.flatten_cons,
        List.length_append, List.sum_cons, List.length_cons, List.length_nil] at ih ⊢
      omega

theorem subs_cons_eq (acc : Option Nat) (b : UInt8) (rest : Bytes) :
    subs acc (b :: rest) =
      if acc.isNone ∧ b = 0x80 then .error .oidNotMinimal
      else if 128 * acc.getD 0 + b.toNat % 128 ≥ 2 ^ maxArcBits then .error .oidArcOverflow
      else if b.toNat ≥ 128 then subs (some (128 * acc.getD 0 + b.toNat % 128)) rest
      else (subs none rest).map (fun l => (128 * acc.getD 0 + b.toNat % 128) :: l) := by
  rw [subs_cons]
  by_cases h1 : acc.isNone ∧ b = 0x80
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : 128 * acc.getD 0 + b.toNat % 128 ≥ 2 ^ maxArcBits
    · rw [ite_eq_left h2]
      rw [ite_eq_left h2]; rfl
    · rw [ite_eq_right h2]
      rw [ite_eq_right h2]
      by_cases h3 : b.toNat ≥ 128
      · rw [ite_eq_left h3, ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right h3]
        cases subs none rest <;> rfl

/-- An arc of `j` octets has at most `3 j` digits. -/
theorem spaced_subs : ∀ (s : Bytes) (acc : Option Nat) (j : Nat) (l : List Nat),
    (∀ v, acc = some v → v < 10 ^ (3 * j)) → (acc = none → j = 0) → subs acc s = .ok l →
    spaced l ≤ 4 * (s.length + j)
  | [], none, _, l, _, _, h => by
    rw [subs_nil_none] at h; cases h; simp [spaced]
  | [], some _, _, _, _, _, h => by rw [subs_nil_some] at h; cases h
  | b :: rest, acc, j, l, hv, hj, h => by
    rw [subs_cons_eq] at h
    have hacc : 128 * acc.getD 0 + b.toNat % 128 < 10 ^ (3 * (j + 1)) := by
      have hp : (10 : Nat) ^ (3 * (j + 1)) = 1000 * 10 ^ (3 * j) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      have h1 : acc.getD 0 < 10 ^ (3 * j) := by
        cases acc with
        | none => exact Nat.pow_pos (by decide)
        | some v => exact hv v rfl
      have := Nat.mod_lt b.toNat (show 128 > 0 by decide)
      omega
    generalize hv' : 128 * acc.getD 0 + b.toNat % 128 = v at h hacc
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · have := spaced_subs rest (some v) (j + 1) l (by rintro _ ⟨⟩; exact hacc) (by simp) h
      simp only [List.length_cons]; omega
    · cases hr : subs none rest with
      | error e => rw [hr] at h; cases h
      | ok l' =>
        rw [hr] at h
        cases h
        have h1 := spaced_subs rest none 0 l' (by simp) (by simp) hr
        have h2 := decimal_length (by omega) hacc
        simp only [spaced, List.map_cons, List.sum_cons, List.length_cons] at h1 ⊢
        omega

theorem decodeRelativeOid_inv {b : Bytes} {arcs : List Nat} (h : decodeRelativeOid b = .ok arcs) :
    b ≠ [] ∧ subs none b = .ok arcs := by
  unfold decodeRelativeOid at h
  cases b with
  | nil => cases h
  | cons x rest => exact ⟨by simp, h⟩

theorem subs_none_ne {b : Bytes} {arcs : List Nat} (hb : b ≠ []) (h : subs none b = .ok arcs) :
    arcs ≠ [] := by
  have key : ∀ (s : Bytes) (v : Nat) (l : List Nat), subs (some v) s = .ok l → l ≠ [] := by
    intro s
    induction s with
    | nil => intro v l h; rw [subs_nil_some] at h; cases h
    | cons b rest ih =>
      intro v l h
      rw [subs_cons_eq] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · exact ih _ _ h
      · cases hr : subs none rest with
        | error e => rw [hr] at h; cases h
        | ok l' => rw [hr] at h; cases h; simp
  cases b with
  | nil => exact absurd rfl hb
  | cons b rest =>
    rw [subs_cons_eq] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · exact key _ _ _ h
    · cases hr : subs none rest with
      | error e => rw [hr] at h; cases h
      | ok l' => rw [hr] at h; cases h; simp

theorem arcs_spec {m : mtc.Message} {l : Bytes} (h : Holds m l) (id : Slice Std.U8)
    (arcs : List Nat) (hid : subs none (bytes id.val) = .ok arcs)
    (hl : l.length + (dotted arcs).length ≤ 580) :
    mtc.Message.arcs m id ⦃ m' => Holds m' (l ++ dotted arcs) ⦄ := by
  unfold mtc.Message.arcs mtc.Message.arcs_loop
  apply loop.spec_decr_nat (fun (x : mtc.Message × Std.Usize) => id.length - x.2.val)
    (fun x => x.2.val ≤ id.length ∧ ∃ pre rest, arcs = pre ++ rest ∧
      subs none (suffix id x.2.val) = .ok rest ∧ (pre = [] ↔ x.2.val = 0) ∧
      Holds x.1 (l ++ dotted pre))
  · rintro ⟨m, p⟩ ⟨hp, pre, rest, ha, hr, h0, hm⟩
    simp only at hp hr h0 hm ⊢
    unfold mtc.Message.arcs_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : p.val < id.length := by scalar_tac
      refine WP.spec_bind (subidentifier_at_spec id p hlt') ?_
      rintro (⟨arc, next⟩ | e) hs
      swap
      · rw [hr] at hs; cases hs
      obtain ⟨hn1, hn2, hs⟩ := hs
      rw [hr] at hs
      cases hr' : subs none (suffix id next.val) with
      | error e => rw [hr'] at hs; cases hs
      | ok rest' =>
        rw [hr'] at hs
        cases hs
        have hle := dotted_append_length (pre ++ [arc.val]) rest'
        rw [List.append_assoc, List.singleton_append, ← ha] at hle
        simp only
        refine WP.spec_bind (Pₘ := fun m1 => Holds m1 (l ++ dotted pre ++ if pre = [] then [] else [0x2e])) ?_ ?_
        · by_cases hp0 : p.val = 0
          · rw [ite_eq_right (show ¬ p > 0#usize by scalar_tac), ite_eq_left (h0.mpr hp0)]
            simpa [WP.spec_ok] using hm
          · have hpre : pre ≠ [] := fun h => hp0 (h0.mp h)
            rw [ite_eq_left (show p > 0#usize by scalar_tac), ite_eq_right hpre]
            rw [dotted_snoc _ _ hpre] at hle
            refine push_spec hm _ ?_
            simp at hle ⊢; omega
        · intro m1 hm1
          have he : l ++ dotted pre ++ (if pre = [] then [] else [0x2e]) ++ decimal arc.val =
              l ++ dotted (pre ++ [arc.val]) := by
            by_cases hpre : pre = []
            · subst hpre; simp [dotted]
            · rw [ite_eq_right hpre, dotted_snoc _ _ hpre]; simp
          refine WP.spec_bind (decimal_spec hm1 arc ?_) ?_
          · rw [← List.length_append, he, List.length_append]; omega
          · intro m2 hm2
            rw [he] at hm2
            simp only [WP.spec_ok]
            exact ⟨⟨hn2, pre ++ [arc.val], rest', by rw [ha]; simp, hr', by simp; omega, hm2⟩,
              by omega⟩
    · rename_i hge
      have : p.val = id.length := by scalar_tac
      have hnil : suffix id p.val = [] := by
        rw [← List.length_eq_zero_iff, suffix_length]; omega
      rw [hnil, subs_nil_none] at hr
      cases hr
      rw [ha, List.append_nil]
      simpa only [WP.spec_ok] using hm
  · exact ⟨by simp, [], arcs, by simp, by simpa [suffix] using hid, by simp, by simpa [dotted] using h⟩

end X509Verify
