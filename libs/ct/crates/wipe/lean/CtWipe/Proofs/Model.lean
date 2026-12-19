/-
The primitive types, and the form the repository's other Lean packages use. They extract their
crates with ct-wipe opaque and define its wipes by hand: a `Plain` value's wipe is its default, and
an array's or a slice's is `mapM` of its items' wipe. The theorems here prove those definitions of
ct-wipe's code.
-/
import CtWipe.Proofs.Wipe

open Aeneas Aeneas.Std Result

namespace ct_wipe

/-! ## The primitive types: every integer is zero, a flag is `false` and a character is NUL -/

theorem u16_wipes : Wipes (wipe.Wipe.Blanket U16.Insts.Ct_wipeWipePlain) (fun _ => 0#u16) 1 :=
  plain_wipes _ _ rfl rfl
theorem u32_wipes : Wipes (wipe.Wipe.Blanket U32.Insts.Ct_wipeWipePlain) (fun _ => 0#u32) 1 :=
  plain_wipes _ _ rfl rfl
theorem u64_wipes : Wipes (wipe.Wipe.Blanket U64.Insts.Ct_wipeWipePlain) (fun _ => 0#u64) 1 :=
  plain_wipes _ _ rfl rfl
theorem u128_wipes : Wipes (wipe.Wipe.Blanket U128.Insts.Ct_wipeWipePlain) (fun _ => 0#u128) 1 :=
  plain_wipes _ _ rfl rfl
theorem usize_wipes :
    Wipes (wipe.Wipe.Blanket Usize.Insts.Ct_wipeWipePlain) (fun _ => 0#usize) 1 :=
  plain_wipes _ _ rfl rfl
theorem i8_wipes : Wipes (wipe.Wipe.Blanket I8.Insts.Ct_wipeWipePlain) (fun _ => 0#i8) 1 :=
  plain_wipes _ _ rfl rfl
theorem i16_wipes : Wipes (wipe.Wipe.Blanket I16.Insts.Ct_wipeWipePlain) (fun _ => 0#i16) 1 :=
  plain_wipes _ _ rfl rfl
theorem i32_wipes : Wipes (wipe.Wipe.Blanket I32.Insts.Ct_wipeWipePlain) (fun _ => 0#i32) 1 :=
  plain_wipes _ _ rfl rfl
theorem i64_wipes : Wipes (wipe.Wipe.Blanket I64.Insts.Ct_wipeWipePlain) (fun _ => 0#i64) 1 :=
  plain_wipes _ _ rfl rfl
theorem i128_wipes : Wipes (wipe.Wipe.Blanket I128.Insts.Ct_wipeWipePlain) (fun _ => 0#i128) 1 :=
  plain_wipes _ _ rfl rfl
theorem isize_wipes :
    Wipes (wipe.Wipe.Blanket Isize.Insts.Ct_wipeWipePlain) (fun _ => 0#isize) 1 :=
  plain_wipes _ _ rfl rfl
theorem bool_wipes : Wipes (wipe.Wipe.Blanket Bool.Insts.Ct_wipeWipePlain) (fun _ => false) 1 :=
  plain_wipes _ _ rfl rfl
theorem char_wipes :
    Wipes (wipe.Wipe.Blanket Char.Insts.Ct_wipeWipePlain) (fun _ => Char.ofNat 0) 1 :=
  plain_wipes _ _ rfl rfl

/-! ## The other packages' definitions -/

theorem mapM_wipe {T : Type _} (W : wipe.Wipe T) (f : T → T) (w : Nat) (h : Wipes W f w)
    (l : List T) : l.mapM W.wipe = ok (l.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.mapM_cons, eq_ok_of_spec (h.wipe x), ih, pure_tc_eq]

/-- A `Plain` value's wipe is its default. -/
theorem plain_wipe_model {T : Type _} (P : wipe.Plain T) (d : T)
    (hd : P.coredefaultDefaultInst.default = ok d)
    (hc : P.coremarkerCopyInst.cloneInst.clone d = ok d) (x : T) :
    wipe.Wipe.Blanket.wipe P x = P.coredefaultDefaultInst.default := by
  rw [hd]; exact eq_ok_of_spec ((plain_wipes P d hd hc).wipe x)

/-- A slice's wipe is `mapM` of its items'. -/
theorem slice_wipe_model {T : Type _} (W : wipe.Wipe T) (f : T → T) (w : Nat) (h : Wipes W f w)
    (s : Slice T) (hw : s.length * w ≤ Usize.max) :
    Slice.Insts.Ct_wipeWipeWipe.wipe W s = (do
      let l ← s.val.mapM W.wipe
      if h : l.length ≤ Usize.max then ok (Slice.from l h) else fail .panic) := by
  have hl : (s.val.map f).length ≤ Usize.max := by rw [List.length_map]; exact s.property
  rw [mapM_wipe W f w h, bind_ok, dite_eq_left hl]
  apply eq_ok_of_spec
  apply WP.spec_mono (slice_wipe W f w h s hw)
  intro r hr
  exact (Slice.eq_iff r _).mpr (by rw [hr, Slice.from_val])

/-- An array's wipe is `mapM` of its items'. -/
theorem array_wipe_model {T : Type _} {N : Std.Usize} (W : wipe.Wipe T) (f : T → T) (w : Nat)
    (h : Wipes W f w) (hw : N.val * w ≤ Usize.max) (a : Array T N) :
    Array.Insts.Ct_wipeWipeWipe.wipe W a = (do
      let l ← a.val.mapM W.wipe
      if h : l.length = N.val then ok (Array.from l h) else fail .panic) := by
  have hl : (a.val.map f).length = N.val := by rw [List.length_map]; exact a.property
  rw [mapM_wipe W f w h, bind_ok, dite_eq_left hl]
  exact eq_ok_of_spec (array_wipe W f w h hw a)

end ct_wipe
