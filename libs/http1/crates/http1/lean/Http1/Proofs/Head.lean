/-
`parse_head` reads a response head as `Spec.Head.parseHead` does, for every buffer.

`parse_head_spec` is the theorem at the public entry: for each buffer, the crate's result is the
specification reader's on the buffer's octets. `Ok(Some(head, used))` comes exactly when the
reader finds a head in the first `HEAD_BYTES_MAX` octets, with its minor version, its status, its
field lines (names lowercased, values without the OWS around them, as `ResponseHead::fieldList`
reads them) and `used` the octets the head takes; `Ok(None)` exactly when the reader needs more
octets and fewer than `HEAD_BYTES_MAX` are there; and `Err(e)` exactly when the reader refuses with
`e`, `TooLarge` included. The pieces are proved in `Proofs/Head/*.lean`, function by function.
The grammar theorems in `Proofs/Head/Grammar.lean` say which octet strings the reader takes;
`parse_head_grammar` puts them together at the public entry: `Ok(Some(..))` exactly for a head of
the grammar within the bounds at the start of the buffer, `Ok(None)` only while a longer buffer
could still be a head, and `Err(..)` only when no longer buffer starts with a head.
-/
import Http1.Proofs.Head.Response
import Http1.Proofs.Head.Grammar
open Aeneas Aeneas.Std Result
open Http1.Head

namespace http1.HeadProof

/-- What `parse_head` gives, against the specification's `parseHead`. -/
def HeadOut
    (r : core.result.Result (Option (head.ResponseHead × Std.Usize)) head.HeadError)
    (R : Except Http1.Head.Error (Option Parsed)) : Prop :=
  match r, R with
  | .Ok (some (h, used)), .ok (some P) => h.minor_version.val = P.minor ∧
      h.status.val = P.status ∧ h.fieldList.map (fun p => (vals p.1, vals p.2)) = P.fields ∧
      used.val = P.used
  | .Ok none, .ok none => True
  | .Err e, .error e' => e = errOf e'
  | _, _ => False

theorem vals_take (l : List Std.U8) (n : Nat) : vals (l.take n) = (vals l).take n := by
  simp [vals, List.map_take]

/-- `parse_head`, for every buffer: the specification reader's result on its octets. -/
theorem parse_head_spec (buf : Slice Std.U8) :
    head.parse_head buf ⦃ r => HeadOut r (parseHead (vals buf.val)) ⦄ := by
  unfold head.parse_head
  step with head_bytes_max_spec as ⟨mx, hmx⟩
  simp only [lift, bind_ok]
  apply WP.spec_bind (get_to_gen buf _)
  rintro o ⟨ho, -⟩
  have hmin : (core.cmp.impls.OrdUsize.min buf.len mx).val ≤ buf.length := by
    rw [core.cmp.impls.OrdUsize.min_val, Slice.len_val]; omega
  obtain ⟨w, rfl, hw⟩ := ho hmin
  simp only [core.option.Option.unwrap_or_default, bind_ok]
  have hwl : w.length ≤ 65536 := by
    simp only [Slice.length, hw, List.length_take, core.cmp.impls.OrdUsize.min_val,
      Slice.len_val, hmx]
    omega
  have hwv : vals w.val = (vals buf.val).take headBytesMax := by
    rw [hw, vals_take, core.cmp.impls.OrdUsize.min_val, Slice.len_val, hmx]
    simp only [headBytesMax, Slice.length]
    rcases Nat.le_total buf.val.length 65536 with h | h
    · rw [Nat.min_eq_left h, List.take_of_length_le (by simp only [vals, List.length_map]; omega),
        List.take_of_length_le (by simp only [vals, List.length_map]; omega)]
    · rw [Nat.min_eq_right h]
  step with response_spec w hwl as ⟨r, hr⟩
  rw [hwv] at hr
  unfold parseHead
  cases r with
  | Ok p =>
    obtain ⟨h, taken⟩ := p
    cases hR : readHead ((vals buf.val).take headBytesMax) with
    | error e => rw [hR] at hr; simp [ResponseOut] at hr
    | ok P =>
      rw [hR] at hr
      simp only [ResponseOut] at hr
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr
      have hm : massert (taken ≤ w.len) = ok () := by
        apply (massert_ok _).mpr
        rw [UScalar.le_equiv, Slice.len_val]; exact h5
      change (do massert (taken ≤ w.len); ok (core.result.Result.Ok (some (h, taken)))) ⦃ r =>
        HeadOut r (Except.ok (some P)) ⦄
      rw [hm]
      simp only [bind_ok, WP.spec_ok, HeadOut]
      exact ⟨h1, h2, h4, h3⟩
  | Err st =>
    cases hR : readHead ((vals buf.val).take headBytesMax) with
    | ok P => rw [hR] at hr; simp [ResponseOut] at hr
    | error e =>
      rw [hR] at hr
      simp only [ResponseOut] at hr
      subst hr
      cases e with
      | more =>
        simp only [stopOf]
        split
        · rename_i hge
          have : headBytesMax ≤ (vals buf.val).length := by
            simp [vals, headBytesMax]; scalar_tac
          simp [WP.spec_ok, HeadOut, this, errOf]
        · rename_i hlt
          have : ¬ headBytesMax ≤ (vals buf.val).length := by
            simp [vals, headBytesMax]; scalar_tac
          simp [WP.spec_ok, HeadOut, this]
      | invalid e => simp [stopOf, WP.spec_ok, HeadOut]

/-- What `parse_head` gives, against the grammar, for a buffer with octets `bs`. -/
def GrammarOut (bs : List Nat)
    (r : core.result.Result (Option (head.ResponseHead × Std.Usize)) head.HeadError) : Prop :=
  match r with
  | .Ok (some (h, used)) => ∃ H : Head, H.Grammar ∧ H.Bounded ∧ H.bytes <+: bs ∧
      h.minor_version.val = H.minor ∧ h.status.val = H.status ∧
      h.fieldList.map (fun p => (vals p.1, vals p.2)) =
        H.fields.map (fun f => (f.name.map lower, f.value)) ∧
      used.val = H.bytes.length
  | .Ok none => bs.length < headBytesMax ∧ (¬ ∃ H : Head, H.Grammar ∧ H.Bounded ∧ H.bytes <+: bs) ∧
      ∃ (ext : List Nat) (H : Head), H.Grammar ∧ bs ++ ext = H.bytes
  | .Err e => ∃ e', e = errOf e' ∧ ∀ ext : List Nat,
      ¬ ∃ H : Head, H.Grammar ∧ H.Bounded ∧ H.bytes <+: bs ++ ext

/-- `parse_head`, for every buffer, against the grammar (RFC 9112 2.1, 2.2, 4, 5): a head of the
grammar within the bounds at the start of the buffer gives `Ok(Some(..))` with what it holds;
`Ok(None)` only for fewer than `HEAD_BYTES_MAX` octets that start a head and hold no whole one;
`Err(..)` only when no buffer these octets start begins with a head within the bounds. -/
theorem parse_head_grammar (buf : Slice Std.U8) :
    head.parse_head buf ⦃ r => GrammarOut (vals buf.val) r ⦄ := by
  apply WP.spec_mono (parse_head_spec buf)
  intro r hr
  rcases r with (_ | ⟨h, used⟩) | e
  · cases hP : parseHead (vals buf.val) with
    | error e' => rw [hP] at hr; simp [HeadOut] at hr
    | ok o =>
      cases o with
      | some P => rw [hP] at hr; simp [HeadOut] at hr
      | none => exact parseHead_none hP
  · cases hP : parseHead (vals buf.val) with
    | error e' => rw [hP] at hr; simp [HeadOut] at hr
    | ok o =>
      cases o with
      | none => rw [hP] at hr; simp [HeadOut] at hr
      | some P =>
        rw [hP] at hr
        obtain ⟨H, hG, hB, hp, rfl⟩ := (parseHead_some _ P).mp hP
        obtain ⟨h1, h2, h3, h4⟩ := hr
        exact ⟨H, hG, hB, hp, h1, h2, h3, h4⟩
  · cases hP : parseHead (vals buf.val) with
    | ok o => rw [hP] at hr; cases o <;> simp [HeadOut] at hr
    | error e' =>
      rw [hP] at hr
      exact ⟨e', hr, fun ext => parseHead_error_no_head hP ext⟩

end http1.HeadProof
