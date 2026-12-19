/-
`until_seeded` and `with_fallback` (src/policy.rs): the Linux and Android fill, proved on the
extracted code. `getrandom` fills the buffer; only when it answers `ENOSYS` (38) or `EPERM` (1)
does the fill open `/dev/random`, wait until a poll says the pool is seeded, and only then open
and read `/dev/urandom`.
-/
module
public import OsEntropy.Proofs.Counted
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace os_entropy

/-- The model of a poll of `/dev/random`, an opaque external: it returns, with an answer.
`Ok true` means the pool is seeded. Kani's `poll_gets_one_writable_entry` shows the call is
given one entry asking for `POLLIN`, with no time limit. -/
def SeededReturns {P : Type _} (S : policy.counted.Seeded P) : Prop :=
  ∀ p : P, ∃ (r : core.result.Result Bool Std.I32) (p' : P), S.poll p = ok (r, p')

theorem SeededReturns.spec {P : Type _} {S : policy.counted.Seeded P} (hS : SeededReturns S)
    (p : P) : S.poll p ⦃ r p' => S.poll p = ok (r, p') ⦄ := by
  obtain ⟨r, p', h⟩ := hS p
  rw [h, WP.spec_ok]
  rfl

/-- The model of opening a device, an opaque external: it returns, with a handle or a code. -/
def OpenReturns {O D : Type _} (O' : policy.counted.Open O D) : Prop :=
  ∀ o : O, ∃ (r : core.result.Result D Std.I32) (o' : O), O'.«open» o = ok (r, o')

/-- What the wait for a seeded pool does with at most `n` polls: it is `Ok` only on a poll that
answers `Ok true`; `Ok false`, `EINTR` (4) and `EAGAIN` (11) poll again; any other code ends the
wait with that code; and the wait is `Exhausted` when the polls run out. -/
inductive SeedRun {P : Type _} (S : policy.counted.Seeded P) :
    Nat → P → core.result.Result Unit EntropyError → P → Prop
  | seeded (n : Nat) (p p' : P) (hpoll : S.poll p = ok (.Ok true, p')) :
      SeedRun S (n + 1) p (.Ok ()) p'
  | empty (n : Nat) (p p' p'' : P) (r : core.result.Result Unit EntropyError)
      (hpoll : S.poll p = ok (.Ok false, p')) (hnext : SeedRun S n p' r p'') :
      SeedRun S (n + 1) p r p''
  | retried (n : Nat) (p p' p'' : P) (code : Std.I32) (r : core.result.Result Unit EntropyError)
      (hpoll : S.poll p = ok (.Err code, p')) (hcode : code = 4#i32 ∨ code = 11#i32)
      (hnext : SeedRun S n p' r p'') :
      SeedRun S (n + 1) p r p''
  | failed (n : Nat) (p p' : P) (code : Std.I32)
      (hpoll : S.poll p = ok (.Err code, p')) (hcode : code ≠ 4#i32 ∧ code ≠ 11#i32) :
      SeedRun S (n + 1) p (.Err (.Failed code)) p'
  | exhausted (p : P) : SeedRun S 0 p (.Err .Exhausted) p

theorem until_seeded_spec {P : Type _} (S : policy.counted.Seeded P) (hS : SeededReturns S)
    (calls : Std.Usize) (p : P) :
    policy.counted.until_seeded S calls p ⦃ r p' => SeedRun S calls.val p r p' ⦄ := by
  unfold policy.counted.until_seeded policy.counted.until_seeded_loop
  have hrun := loop_run
    (fun x => policy.counted.until_seeded_loop.body S calls x.1 x.2)
    (fun x => calls.val - x.2.val) (fun _ => True)
    (fun x y => SeedRun S (calls.val - x.2.val) x.1 y.1 y.2)
    (by
      rintro ⟨q, m⟩ -
      unfold policy.counted.until_seeded_loop.body
      by_cases hm : m < calls
      · have hm' : m.val < calls.val := hm
        have hn : calls.val - m.val = (calls.val - (m.val + 1)) + 1 := by omega
        simp only [hm, ite_true]
        step with hS.spec q as ⟨r, q', hpoll⟩
        cases r with
        | Ok b =>
          cases b with
          | true =>
            simp only [ite_true, WP.spec_ok, Steps, hn]
            exact SeedRun.seeded _ q q' hpoll
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            step as ⟨m1, hm1⟩
            simp only [Steps]
            refine ⟨trivial, by omega, ?_⟩
            rintro ⟨r', q''⟩ hnext
            simp only [hm1] at hnext ⊢
            rw [hn]
            exact SeedRun.empty _ q q' q'' r' hpoll hnext
        | Err code =>
          simp only
          by_cases h4 : code != policy.counted.EINTR
          · have h4' : code ≠ 4#i32 := by
              simp only [bne_iff_ne, ne_eq] at h4
              unfold policy.counted.EINTR at h4; exact h4
            simp only [h4, ite_true]
            by_cases h11 : code != policy.counted.EAGAIN
            · have h11' : code ≠ 11#i32 := by
                simp only [bne_iff_ne, ne_eq] at h11
                unfold policy.counted.EAGAIN at h11; exact h11
              simp only [h11, ite_true, WP.spec_ok, Steps, hn]
              exact SeedRun.failed _ q q' code hpoll ⟨h4', h11'⟩
            · have h11' : code = 11#i32 := by
                simp only [bne_iff_ne, ne_eq] at h11
                unfold policy.counted.EAGAIN at h11; exact Decidable.of_not_not h11
              simp only [h11, Bool.false_eq_true, ite_false]
              step as ⟨m1, hm1⟩
              simp only [Steps]
              refine ⟨trivial, by omega, ?_⟩
              rintro ⟨r', q''⟩ hnext
              simp only [hm1] at hnext ⊢
              rw [hn]
              exact SeedRun.retried _ q q' q'' code r' hpoll (Or.inr h11') hnext
          · have h4' : code = 4#i32 := by
              simp only [bne_iff_ne, ne_eq] at h4
              unfold policy.counted.EINTR at h4; exact Decidable.of_not_not h4
            simp only [h4, Bool.false_eq_true, ite_false]
            step as ⟨m1, hm1⟩
            simp only [Steps]
            refine ⟨trivial, by omega, ?_⟩
            rintro ⟨r', q''⟩ hnext
            simp only [hm1] at hnext ⊢
            rw [hn]
            exact SeedRun.retried _ q q' q'' code r' hpoll (Or.inl h4') hnext
      · have hn : calls.val - m.val = 0 := by have : ¬ m.val < calls.val := hm; omega
        simp only [hm, ite_false, WP.spec_ok, Steps, hn]
        exact SeedRun.exhausted q)
    (p, 0#usize) trivial
  apply WP.spec_mono hrun
  rintro ⟨r, p'⟩ h
  simpa using h

/-- The states a wait reaches from `p` by polls that answer that the pool isn't seeded yet
(`Ok false`) or ask to poll again (`EINTR` (4) or `EAGAIN` (11)). -/
inductive SeedRun.Waited {P : Type _} (S : policy.counted.Seeded P) : P → P → Prop
  | here (p : P) : SeedRun.Waited S p p
  | next (p p' q : P) (r : core.result.Result Bool Std.I32) (hpoll : S.poll p = ok (r, p'))
      (hagain : r = .Ok false ∨ ∃ code, r = .Err code ∧ (code = 4#i32 ∨ code = 11#i32))
      (hnext : SeedRun.Waited S p' q) : SeedRun.Waited S p q

/-- A wait from `p` that ends `Ok` ends on its own poll answering that the pool is seeded: the
poll of a state `q` the wait reached from `p`, whose next state is the one the wait returns. -/
theorem SeedRun.ok_seeded {P : Type _} {S : policy.counted.Seeded P} {n : Nat} {p p' : P}
    (h : SeedRun S n p (.Ok ()) p') :
    ∃ q, SeedRun.Waited S p q ∧ S.poll q = ok (.Ok true, p') := by
  generalize hr : (core.result.Result.Ok () : core.result.Result Unit EntropyError) = r at h
  induction h with
  | seeded _ q q' hpoll => exact ⟨q, .here q, hpoll⟩
  | empty _ q q' _ _ hpoll _ ih =>
    obtain ⟨s, hw, hs⟩ := ih hr
    exact ⟨s, .next q q' s _ hpoll (Or.inl rfl) hw, hs⟩
  | retried _ q q' _ code _ hpoll hcode _ ih =>
    obtain ⟨s, hw, hs⟩ := ih hr
    exact ⟨s, .next q q' s _ hpoll (Or.inr ⟨code, rfl, hcode⟩) hw, hs⟩
  | failed => cases hr
  | exhausted => cases hr

theorem OpenReturns.spec {O D : Type _} {O' : policy.counted.Open O D} (hO : OpenReturns O')
    (o : O) : O'.«open» o ⦃ r o' => O'.«open» o = ok (r, o') ⦄ := by
  obtain ⟨r, o', h⟩ := hO o
  rw [h, WP.spec_ok]
  rfl

/-- Every wait and every read in the fill gets 64 calls. -/
theorem max_entropy_calls_val : MAX_ENTROPY_CALLS.val = 64 := by
  unfold MAX_ENTROPY_CALLS; rfl

/-- What the fallback does with the buffer `bytes`. It opens `/dev/random`; a failure ends the
fill with its code. It waits for a seeded pool; a wait that does not end `Ok` ends the fill with
its error and touches no byte. Only after a seeded answer does it open `/dev/urandom`; a failure
ends the fill with its code. It then fills the buffer from `/dev/urandom` as `FullRun` says. -/
inductive FallbackRun {Poll Read OR OU : Type _} (S : policy.counted.Seeded Poll)
    (Rd : policy.counted.Counted Read) (O : policy.counted.Open OR Poll)
    (O1 : policy.counted.Open OU Read) :
    List Std.U8 → OR → OU → core.result.Result Unit EntropyError → List Std.U8 → OR → OU → Prop
  | random_failed (bytes : List Std.U8) (random random' : OR) (urandom : OU) (code : Std.I32)
      (hopen : O.«open» random = ok (.Err code, random')) :
      FallbackRun S Rd O O1 bytes random urandom (.Err (.Failed code)) bytes random' urandom
  | unseeded (bytes : List Std.U8) (random random' : OR) (urandom : OU) (poll poll' : Poll)
      (e : EntropyError) (hopen : O.«open» random = ok (.Ok poll, random'))
      (hwait : SeedRun S 64 poll (.Err e) poll') :
      FallbackRun S Rd O O1 bytes random urandom (.Err e) bytes random' urandom
  | urandom_failed (bytes : List Std.U8) (random random' : OR) (urandom urandom' : OU)
      (poll poll' : Poll) (code : Std.I32) (hopen : O.«open» random = ok (.Ok poll, random'))
      (hwait : SeedRun S 64 poll (.Ok ()) poll')
      (hopen1 : O1.«open» urandom = ok (.Err code, urandom')) :
      FallbackRun S Rd O O1 bytes random urandom (.Err (.Failed code)) bytes random' urandom'
  | read (bytes out : List Std.U8) (random random' : OR) (urandom urandom' : OU)
      (poll poll' : Poll) (rd rd' : Read) (r : core.result.Result Unit EntropyError)
      (hopen : O.«open» random = ok (.Ok poll, random'))
      (hwait : SeedRun S 64 poll (.Ok ()) poll')
      (hopen1 : O1.«open» urandom = ok (.Ok rd, urandom'))
      (hread : FullRun Rd 64 rd bytes r rd' out) :
      FallbackRun S Rd O O1 bytes random urandom r out random' urandom'

theorem fallback_spec {Poll Read OR OU : Type _} (S : policy.counted.Seeded Poll)
    (Rd : policy.counted.Counted Read) (O : policy.counted.Open OR Poll)
    (O1 : policy.counted.Open OU Read) (hS : SeededReturns S) (hRd : CountedReturns Rd)
    (hO : OpenReturns O) (hO1 : OpenReturns O1) (bytes : Slice Std.U8) (random : OR)
    (urandom : OU) :
    policy.counted.fallback S Rd O O1 bytes random urandom ⦃ r b' random' urandom' =>
      b'.val.length = bytes.val.length ∧
        FallbackRun S Rd O O1 bytes.val random urandom r b'.val random' urandom' ⦄ := by
  unfold policy.counted.fallback
  step with hO.spec random as ⟨r, random', hopen⟩
  cases r with
  | Err code =>
    simp only [WP.spec_ok]
    exact ⟨rfl, FallbackRun.random_failed _ random random' urandom code hopen⟩
  | Ok poll =>
    simp only
    step with until_seeded_spec S hS MAX_ENTROPY_CALLS poll as ⟨rs, poll', hwait⟩
    rw [max_entropy_calls_val] at hwait
    cases rs with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      step*
      exact FallbackRun.unseeded _ random random' urandom poll poll' e hopen hwait
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with hO1.spec urandom as ⟨r2, urandom', hopen1⟩
      cases r2 with
      | Err code =>
        simp only [WP.spec_ok]
        exact ⟨rfl, FallbackRun.urandom_failed _ random random' urandom urandom' poll poll' code
          hopen hwait hopen1⟩
      | Ok rd =>
        simp only
        step with until_full_spec Rd hRd bytes MAX_ENTROPY_CALLS rd as ⟨r3, b', rd', hl, hread⟩
        rw [max_entropy_calls_val] at hread
        exact ⟨hl, FallbackRun.read _ _ random random' urandom urandom' poll poll' rd rd' r3 hopen
          hwait hopen1 hread⟩

/-- The codes that send the fill to the fallback: `ENOSYS` (38), no `getrandom` syscall, and
`EPERM` (1), refused by a seccomp filter. -/
def Refused (r : core.result.Result Unit EntropyError) : Prop :=
  r = .Err (.Failed 38#i32) ∨ r = .Err (.Failed 1#i32)

/-- `with_fallback` returns for every buffer, keeps its length, and fills it from `getrandom` as
`FullRun` says; only when that ends `ENOSYS` or `EPERM` does it go on to the fallback, which
`FallbackRun` describes, and otherwise its result is `getrandom`'s. -/
theorem with_fallback_spec {Call Poll Read OR OU : Type _} (R : policy.counted.Counted Call)
    (S : policy.counted.Seeded Poll) (Rd : policy.counted.Counted Read)
    (O : policy.counted.Open OR Poll) (O1 : policy.counted.Open OU Read)
    (hR : CountedReturns R) (hS : SeededReturns S) (hRd : CountedReturns Rd)
    (hO : OpenReturns O) (hO1 : OpenReturns O1) (bytes : Slice Std.U8) (g : Call) (random : OR)
    (urandom : OU) :
    policy.counted.with_fallback R S Rd O O1 bytes g random urandom ⦃ r b' g' random' urandom' =>
      b'.val.length = bytes.val.length ∧ ∃ (r1 : core.result.Result Unit EntropyError)
        (b1 : List Std.U8), FullRun R 64 g bytes.val r1 g' b1 ∧
        ((¬ Refused r1 ∧ r = r1 ∧ b'.val = b1 ∧ random' = random ∧ urandom' = urandom) ∨
          (Refused r1 ∧ FallbackRun S Rd O O1 b1 random urandom r b'.val random' urandom')) ⦄ := by
  unfold policy.counted.with_fallback
  step with until_full_spec R hR bytes MAX_ENTROPY_CALLS g as ⟨r1, b1, g', hl1, hrun⟩
  rw [max_entropy_calls_val] at hrun
  cases r1 with
  | Ok u =>
    cases u
    simp only [WP.spec_ok]
    exact ⟨hl1, _, _, hrun, Or.inl ⟨by simp [Refused], rfl, rfl, rfl, rfl⟩⟩
  | Err e =>
    simp only
    cases e with
    | Failed code =>
      simp only
      by_cases h38 : code = policy.counted.ENOSYS
      · have h38' : code = 38#i32 := by unfold policy.counted.ENOSYS at h38; exact h38
        simp only [h38, ite_true]
        step with fallback_spec S Rd O O1 hS hRd hO hO1 b1 random urandom as
          ⟨r2, b2, random', urandom', hl2, hfb⟩
        refine ⟨by rw [hl2, hl1], _, _, hrun, Or.inr ⟨Or.inl ?_, hfb⟩⟩
        rw [h38']
      · have h38' : code ≠ 38#i32 := by unfold policy.counted.ENOSYS at h38; exact h38
        simp only [h38, ite_false]
        by_cases h1 : code = policy.counted.EPERM
        · have h1' : code = 1#i32 := by unfold policy.counted.EPERM at h1; exact h1
          simp only [h1, ite_true]
          step with fallback_spec S Rd O O1 hS hRd hO hO1 b1 random urandom as
            ⟨r2, b2, random', urandom', hl2, hfb⟩
          refine ⟨by rw [hl2, hl1], _, _, hrun, Or.inr ⟨Or.inr ?_, hfb⟩⟩
          rw [h1']
        · have h1' : code ≠ 1#i32 := by unfold policy.counted.EPERM at h1; exact h1
          simp only [h1, ite_false, WP.spec_ok]
          refine ⟨hl1, _, _, hrun, Or.inl ⟨?_, rfl, rfl, rfl, rfl⟩⟩
          simp only [Refused, core.result.Result.Err.injEq, EntropyError.Failed.injEq]
          exact fun h => h.elim h38' h1'
    | Exhausted =>
      simp only [WP.spec_ok]
      exact ⟨hl1, _, _, hrun, Or.inl ⟨by simp [Refused], rfl, rfl, rfl, rfl⟩⟩
    | Unsupported =>
      simp only [WP.spec_ok]
      exact ⟨hl1, _, _, hrun, Or.inl ⟨by simp [Refused], rfl, rfl, rfl, rfl⟩⟩

/-- A fallback that ends `Ok` opened `/dev/random`, and the wait on that handle ended on its own
poll answering that the pool is seeded; it then opened `/dev/urandom` and filled every byte
from it. -/
theorem FallbackRun.ok_seeded {Poll Read OR OU : Type _} {S : policy.counted.Seeded Poll}
    {Rd : policy.counted.Counted Read} {O : policy.counted.Open OR Poll}
    {O1 : policy.counted.Open OU Read} {bytes out : List Std.U8} {random random' : OR}
    {urandom urandom' : OU}
    (h : FallbackRun S Rd O O1 bytes random urandom (.Ok ()) out random' urandom') :
    (∃ poll poll' q, O.«open» random = ok (.Ok poll, random') ∧ SeedRun.Waited S poll q ∧
      S.poll q = ok (.Ok true, poll')) ∧
      ∃ rd rd', O1.«open» urandom = ok (.Ok rd, urandom') ∧ FullRun Rd 64 rd bytes (.Ok ()) rd' out := by
  cases h with
  | read =>
    obtain ⟨q, hw, hq⟩ := SeedRun.ok_seeded (n := 64) (by assumption)
    exact ⟨⟨_, _, q, by assumption, hw, hq⟩, _, _, by assumption, by assumption⟩

/-- The Linux and Android fill is `Ok` only when `getrandom` filled every byte, or when
`getrandom` was refused (`ENOSYS` or `EPERM`), the fill opened `/dev/random`, the wait on that
handle ended on its own poll answering that the pool is seeded, and `/dev/urandom` then filled
every byte. -/
theorem with_fallback_ok {Call Poll Read OR OU : Type _} (R : policy.counted.Counted Call)
    (S : policy.counted.Seeded Poll) (Rd : policy.counted.Counted Read)
    (O : policy.counted.Open OR Poll) (O1 : policy.counted.Open OU Read)
    (hR : CountedReturns R) (hS : SeededReturns S) (hRd : CountedReturns Rd)
    (hO : OpenReturns O) (hO1 : OpenReturns O1) (bytes : Slice Std.U8) (g : Call) (random : OR)
    (urandom : OU) :
    policy.counted.with_fallback R S Rd O O1 bytes g random urandom ⦃ r b' g' random' urandom' =>
      r = .Ok () → b'.val.length = bytes.val.length ∧
        (FullRun R 64 g bytes.val (.Ok ()) g' b'.val ∨
          ∃ r1 b1, Refused r1 ∧ FullRun R 64 g bytes.val r1 g' b1 ∧
            (∃ poll poll' q, O.«open» random = ok (.Ok poll, random') ∧ SeedRun.Waited S poll q ∧
              S.poll q = ok (.Ok true, poll')) ∧
            ∃ rd rd', O1.«open» urandom = ok (.Ok rd, urandom') ∧
              FullRun Rd 64 rd b1 (.Ok ()) rd' b'.val) ⦄ := by
  apply WP.spec_mono (with_fallback_spec R S Rd O O1 hR hS hRd hO hO1 bytes g random urandom)
  rintro ⟨r, b', g', random', urandom'⟩ ⟨hl, r1, b1, hrun, hcase⟩ hok
  subst hok
  refine ⟨hl, ?_⟩
  rcases hcase with ⟨-, hr, hb, -, -⟩ | ⟨href, hfb⟩
  · subst hr; rw [hb]; exact Or.inl hrun
  · exact Or.inr ⟨r1, b1, href, hrun, hfb.ok_seeded⟩

/-- A fill whose wait on `/dev/random` never gets a seeded answer, from any state its own polls
reach, leaves the buffer as it was and fails: the fill never reads `/dev/urandom` unseeded. -/
theorem FallbackRun.unseeded_untouched {Poll Read OR OU : Type _}
    {S : policy.counted.Seeded Poll} {Rd : policy.counted.Counted Read}
    {O : policy.counted.Open OR Poll} {O1 : policy.counted.Open OU Read}
    {bytes out : List Std.U8} {random random' : OR} {urandom urandom' : OU}
    {r : core.result.Result Unit EntropyError}
    (h : FallbackRun S Rd O O1 bytes random urandom r out random' urandom')
    (hnever : ∀ poll random'' q q', O.«open» random = ok (.Ok poll, random'') →
      SeedRun.Waited S poll q → S.poll q ≠ ok (.Ok true, q')) :
    (∃ e, r = .Err e) ∧ out = bytes ∧ urandom' = urandom := by
  cases h with
  | random_failed => exact ⟨⟨_, rfl⟩, rfl, rfl⟩
  | unseeded => exact ⟨⟨_, rfl⟩, rfl, rfl⟩
  | urandom_failed =>
    obtain ⟨q, hw, hq⟩ := SeedRun.ok_seeded (n := 64) (by assumption)
    exact absurd hq (hnever _ _ q _ (by assumption) hw)
  | read =>
    obtain ⟨q, hw, hq⟩ := SeedRun.ok_seeded (n := 64) (by assumption)
    exact absurd hq (hnever _ _ q _ (by assumption) hw)

end os_entropy
