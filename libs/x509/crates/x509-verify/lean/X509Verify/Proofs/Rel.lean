import X509Verify.Funs
import X509.Spec.Der

/-!
# The extracted Rust's values as the specification's

The DER core keeps positions into the caller's input and fixed-width integers; the
specification works on octet lists and natural numbers. These maps carry a Rust value to the
specification value it stands for, so each theorem states that the extracted function returns
the specification's answer.
-/

open Aeneas Aeneas.Std Result
open x509_verify

namespace X509Verify

/-- An octet as the specification's. -/
def byte (b : Std.U8) : UInt8 := UInt8.ofNat b.val

/-- Octets as the specification's. -/
def bytes (l : List Std.U8) : X509.Spec.Der.Bytes := l.map byte

/-- The specification's constructor for each refusal: `DerError::name` names the same one. -/
def err : der.DerError → X509.Spec.Der.Error
  | .Truncated => .truncated
  | .TagNotMinimal => .tagNotMinimal
  | .TagNumberOverflow => .tagNumberOverflow
  | .IndefiniteLength => .indefiniteLength
  | .ReservedLength => .reservedLength
  | .LengthNotMinimal => .lengthNotMinimal
  | .LengthBeyondInput => .lengthBeyondInput
  | .TrailingData => .trailingData
  | .DepthExceeded => .depthExceeded
  | .TooManyElements => .tooManyElements
  | .UnexpectedTag => .unexpectedTag
  | .ConstructedForm => .constructedForm
  | .PrimitiveForm => .primitiveForm
  | .BooleanLength => .booleanLength
  | .BooleanValue => .booleanValue
  | .IntegerEmpty => .integerEmpty
  | .IntegerNotMinimal => .integerNotMinimal
  | .BitStringEmpty => .bitStringEmpty
  | .UnusedBitsRange => .unusedBitsRange
  | .UnusedBitsNonzero => .unusedBitsNonzero
  | .NullNotEmpty => .nullNotEmpty
  | .OidEmpty => .oidEmpty
  | .OidNotMinimal => .oidNotMinimal
  | .OidTruncated => .oidTruncated
  | .OidArcOverflow => .oidArcOverflow
  | .TimeFormat => .timeFormat
  | .TimeRange => .timeRange
  | .StringCharacter => .stringCharacter
  | .Utf8Invalid => .utf8Invalid
  | .SetOfUnsorted => .setOfUnsorted
  | .ExplicitDefault => .explicitDefault
  | .NamedBitsTrailingZero => .namedBitsTrailingZero

attribute [simp] err

/-- Every refusal is a distinct specification refusal. -/
theorem err_injective : Function.Injective err := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

def cls : der.Class → X509.Spec.Der.TagClass
  | .Universal => .universal
  | .Application => .application
  | .ContextSpecific => .contextSpecific
  | .Private => .private

/-- A tag as the specification's. -/
def tag (t : der.Tag) : X509.Spec.Der.Tag := ⟨cls t.«class», t.constructed, t.number.val⟩

/-- A Rust result as the specification's, with `f` on the value. -/
def res {α β : Type} (f : α → β) : core.result.Result α der.DerError → Except X509.Spec.Der.Error β
  | .Ok a => .ok (f a)
  | .Err e => .error (err e)

@[simp] theorem res_ok {α β : Type} (f : α → β) (a : α) : res f (.Ok a) = .ok (f a) := rfl
@[simp] theorem res_err {α β : Type} (f : α → β) (e : der.DerError) :
    res f (.Err e) = .error (err e) := rfl

@[simp] theorem bytes_nil : bytes [] = [] := rfl
@[simp] theorem bytes_cons (b : Std.U8) (l : List Std.U8) : bytes (b :: l) = byte b :: bytes l := rfl
@[simp] theorem bytes_length (l : List Std.U8) : (bytes l).length = l.length := by simp [bytes]
@[simp] theorem bytes_drop (l : List Std.U8) (n : Nat) : bytes (l.drop n) = (bytes l).drop n := by
  simp [bytes, List.map_drop]
@[simp] theorem bytes_take (l : List Std.U8) (n : Nat) : bytes (l.take n) = (bytes l).take n := by
  simp [bytes, List.map_take]
@[simp] theorem bytes_append (a b : List Std.U8) : bytes (a ++ b) = bytes a ++ bytes b := by
  simp [bytes]
@[simp] theorem byte_toNat (b : Std.U8) : (byte b).toNat = b.val := by
  have : b.val < 256 := by scalar_tac
  simp [byte, Nat.mod_eq_of_lt this]

theorem byte_eq_iff (b : Std.U8) (n : Nat) (hn : n < 256) : byte b = UInt8.ofNat n ↔ b.val = n := by
  constructor
  · intro h; have := congrArg UInt8.toNat h; simp at this; omega
  · intro h; simp [byte, h]

theorem byte_injective : Function.Injective byte := by
  intro a b h
  have := congrArg UInt8.toNat h
  simp only [byte_toNat] at this
  exact UScalar.eq_of_val_eq this

/-- A Rust result and a specification result agree: both succeed with values related by `rel`, or
both refuse with the same error. -/
def Agrees {α β : Type} (rel : α → β → Prop) :
    core.result.Result α der.DerError → Except X509.Spec.Der.Error β → Prop
  | .Ok a, .ok b => rel a b
  | .Err e, .error e' => err e = e'
  | _, _ => False

@[simp] theorem agrees_ok_ok {α β : Type} (rel : α → β → Prop) (a : α) (b : β) :
    Agrees rel (.Ok a) (.ok b) ↔ rel a b := Iff.rfl
@[simp] theorem agrees_err_err {α β : Type} (rel : α → β → Prop) (e : der.DerError)
    (e' : X509.Spec.Der.Error) : Agrees rel (.Err e) (.error e') ↔ err e = e' := Iff.rfl
@[simp] theorem agrees_ok_err {α β : Type} (rel : α → β → Prop) (a : α) (e' : X509.Spec.Der.Error) :
    ¬ Agrees rel (.Ok a) (.error e') := id
@[simp] theorem agrees_err_ok {α β : Type} (rel : α → β → Prop) (e : der.DerError) (b : β) :
    ¬ Agrees rel (.Err e) (.ok b) := id

@[simp] theorem except_throw {α : Type} (e : X509.Spec.Der.Error) :
    (throw e : Except X509.Spec.Der.Error α) = .error e := rfl
@[simp] theorem except_pure {α : Type} (a : α) :
    (pure a : Except X509.Spec.Der.Error α) = .ok a := rfl

@[simp] theorem except_pure' {α : Type} (a : α) :
    (Except.pure a : Except X509.Spec.Der.Error α) = .ok a := rfl

@[simp] theorem except_error_bind {α β : Type} (e : X509.Spec.Der.Error)
    (f : α → Except X509.Spec.Der.Error β) : (Except.error e >>= f) = .error e := rfl
@[simp] theorem except_ok_bind {α β : Type} (a : α)
    (f : α → Except X509.Spec.Der.Error β) : (Except.ok a >>= f) = f a := rfl

/-- Rust's `?` on a result that agrees with the specification's: the rest of the function, run on
related values, agrees with the specification's continuation. -/
theorem try_bind {α β γ δ : Type} {rel : α → β → Prop} {rel' : γ → δ → Prop}
    (r : core.result.Result α der.DerError) (s : Except X509.Spec.Der.Error β)
    (h : Agrees rel r s) (k : α → Result (core.result.Result γ der.DerError))
    (k' : β → Except X509.Spec.Der.Error δ)
    (hk : ∀ a b, rel a b → k a ⦃ x => Agrees rel' x (k' b) ⦄) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue v => k v
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual γ
          (core.convert.FromSame der.DerError) residual) ⦃ x => Agrees rel' x (s >>= k') ⦄ := by
  cases r with
  | Ok a =>
    cases s with
    | ok b =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact hk a b h
    | error e => exact absurd h id
  | Err e =>
    cases s with
    | ok b => exact absurd h id
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      simpa [core.convert.FromSame] using h

theorem agrees_ok_inv {α β : Type} {rel : α → β → Prop} {a : α} {s : Except X509.Spec.Der.Error β}
    (h : Agrees rel (.Ok a) s) : ∃ b, s = .ok b ∧ rel a b := by
  cases s with
  | ok b => exact ⟨b, rfl, h⟩
  | error e => exact absurd h id

theorem agrees_err_inv {α β : Type} {rel : α → β → Prop} {e : der.DerError}
    {s : Except X509.Spec.Der.Error β} (h : Agrees rel (.Err e) s) : s = .error (err e) := by
  cases s with
  | ok b => exact absurd h id
  | error e' => exact congrArg Except.error h.symm

/-- Rust's `?` on an `Err` returns it. -/
macro "rust_try_err" : tactic =>
  `(tactic| (simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok, except_error_bind,
    agrees_err_err]))

/-- Rust's `?` on an `Ok` continues with its value. -/
macro "rust_try_ok" : tactic =>
  `(tactic| (simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
    except_ok_bind, Function.uncurry_apply_pair]))

/-- The specification's input from a Rust position: the octets from `pos` on. -/
abbrev suffix (input : Slice Std.U8) (pos : Nat) : X509.Spec.Der.Bytes := (bytes input.val).drop pos

end X509Verify
