import TlsClient.Proofs.LinkInput
import TlsClient.Proofs.Versions

/-!
# `LinkClient::input`

The server's octets in pieces of any length: the hello's, then the chosen version's client's.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP TlsClient.RecordP
  TlsClient.MessageP TlsClient.ScheduleP TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P

variable {P V H K E D Pk : Type}

/-- The environment that `LinkClient::input` gives the link client: the server's name as the
client keeps it, and the link client's signature schemes. -/
def linkEnv (p : P) (config : client.Config V) (n : Slice Std.U8) : handshake.Env P V :=
  ⟨p, config, .Dns n, Array.to_slice link.hello.SCHEMES⟩

/-- The link client after the server's octets `seen`, of which the caller has read the
application data `dlv`: its laws hold and its state is `LinkInv`'s. -/
def ClientInv (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (cfg : Tls.Spec.ClientConfig Pk)
    (cfg12 : Tls.Spec.Tls12.Config12 Pk) (auth : Tls.Spec.Authentication Pk)
    (rel : x509_verify.signature.PublicKey → Pk → Prop) (hV hD : Tls.Spec.Hello)
    (x : link.LinkClient P V H K E D) (seen : List Std.U8) (dlv : ByteArray) : Prop :=
  HelloSimX L13 hV hD ∧ x.name_len.val ≤ 253 ∧ ∃ n : Slice Std.U8,
    n.val = x.name.val.take x.name_len.val ∧
    Laws pinst.providerProviderInst vinst Abs (linkEnv x.provider x.config n) cfg ∧
    Laws12 pinst vinst (linkEnv x.provider x.config n) Abs cfg12 rel ∧
    (∀ o f, Laws12 pinst vinst (linkEnv x.provider x.config n) Abs (cfg12Of auth x.config.alpn o f) rel) ∧
    LinkInv pinst vinst Abs (linkEnv x.provider x.config n) cfg cfg12 auth n.val hV hD seen dlv x.link

/-- What `LinkClient::input` leaves after `data`. -/
def ClientOut (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (cfg : Tls.Spec.ClientConfig Pk)
    (cfg12 : Tls.Spec.Tls12.Config12 Pk) (auth : Tls.Spec.Authentication Pk)
    (rel : x509_verify.signature.PublicKey → Pk → Prop) (hV hD : Tls.Spec.Hello)
    (seen : List Std.U8) (dlv : ByteArray) (data : List Std.U8)
    (y : core.result.Result Std.Usize error.Error × link.LinkClient P V H K E D) : Prop :=
  match y.1 with
  | .Ok n => (∀ e, ¬ FailsWith (toPhase y.2.link) e) ∧ n.val ≤ data.length ∧
      (n.val = data.length ∨ Pending (toPhase y.2.link)) ∧
      ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD y.2 (seen ++ data.take n.val) dlv
  | .Err e => FailsWith (toPhase y.2.link) e ∧ ∃ n ≤ data.length,
      ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD y.2 (seen ++ data.take n) dlv

/-- `LinkClient::input`: the server's octets in pieces of any length. -/
theorem link_input_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    (hguard : VersionsP.DitReturns)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {cfg12 : Tls.Spec.Tls12.Config12 Pk} {auth : Tls.Spec.Authentication Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} {hV hD : Tls.Spec.Hello}
    {x : link.LinkClient P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv) (data : Slice Std.U8) :
    link.LinkClient.input pinst vinst x data ⦃ y =>
      ClientOut pinst vinst Abs cfg cfg12 auth rel hV hD seen dlv data.val y ⦄ := by
  obtain ⟨hsim, hlen, n, hnv, law, law12c, law12, hph⟩ := hx
  rcases x with ⟨prov, conf, nm, len, l⟩
  dsimp only at hlen hnv law law12c law12 hph
  past_guard hguard link.LinkClient.input
  simp only [lift, bind_ok]
  obtain ⟨o, ho, t, rfl, htv, -⟩ := ChecksP.ok_of_spec
    (PrfP.get_range_to_spec (Array.to_slice nm) len (by simp [Slice.length]; omega))
  rw [ho]
  simp only [bind_ok, Msgs12P.unwrap_some]
  have htn : t = n := Slice.ext _ _ (by rw [htv, hnv, Array.val_to_slice])
  subst htn
  have hmk : ∀ (l' : link.Link P H K E D) (m : Nat) (d' : ByteArray),
      LinkInv pinst vinst Abs (linkEnv prov conf t) cfg cfg12 auth t.val hV hD
        (seen ++ data.val.take m) d' l' →
      ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD ⟨prov, conf, nm, len, l'⟩
        (seen ++ data.val.take m) d' :=
    fun l' m d' h => ⟨hsim, hlen, t, hnv, law, law12c, law12, h⟩
  cases l with
  | Tls13 c =>
    dsimp only
    apply WP.spec_bind (in13_spec (X := L13) (cfg12 := cfg12) (auth := auth) (hV := hV) (hD := hD) law hph data)
    rintro ⟨r, c1⟩ hy
    try simp only [uncurry_apply_pair]
    try simp only [WP.spec_ok]
    cases r with
    | Ok n => exact ⟨hy.1, hy.2.1, hy.2.2.1, hmk (.Tls13 c1) _ _ hy.2.2.2⟩
    | Err e => obtain ⟨k1, n, hn, k2⟩ := hy; exact ⟨k1, n, hn, hmk (.Tls13 c1) _ _ k2⟩
  | Tls12 c =>
    dsimp only
    apply WP.spec_bind (in12_spec (X := L13) (cfg := cfg) (auth := auth) (hV := hV) (hD := hD) law12c hph data)
    rintro ⟨r, c1⟩ hy
    try simp only [uncurry_apply_pair]
    try simp only [WP.spec_ok]
    cases r with
    | Ok n => exact ⟨hy.1, hy.2.1, hy.2.2.1, hmk (.Tls12 c1) _ _ hy.2.2.2⟩
    | Err e => obtain ⟨k1, n, hn, k2⟩ := hy; exact ⟨k1, n, hn, hmk (.Tls12 c1) _ _ k2⟩
  | Failed e o =>
    try simp only [WP.spec_ok]
    exact ⟨rfl, 0, by omega, hmk (.Failed e o) _ _ (by simpa using hph)⟩
  | Closed _ => exact hph.elim
  | Hello h =>
    have hdlv : dlv = ByteArray.empty := hph.2.2.2.2.1
    subst hdlv
    simp only [core.mem.replace]
    apply WP.spec_bind (hello_input_spec (n := t) rfl law law12 hph data)
    rintro ⟨next, used⟩ ⟨hu, hhello, hpi⟩
    dsimp only at hu hhello hpi
    try simp only [uncurry_apply_pair]
    obtain ⟨u, hut, huv⟩ := Msgs12P.from_get data used hu
    simp only [hut, bind_ok, Msgs12P.unwrap_some]
    cases next with
    | Hello h' =>
      try simp only [link.failure, bind_ok]
      step as ⟨i, hi⟩
      try simp only [WP.spec_ok]
      have := hhello ⟨h', rfl⟩
      refine ⟨fun e h => h, by omega, Or.inl (by omega), ?_⟩
      rw [hi, Nat.add_zero]
      exact hmk _ _ _ hpi
    | Failed e o =>
      simp only [link.failure, bind_ok, WP.spec_ok]
      exact ⟨rfl, used.val, hu, hmk _ _ _ hpi⟩
    | Closed _ => exact hpi.elim
    | Tls13 c =>
      rw [is_empty_ok]
      simp only [bind_ok]
      split_ifs with hre
      · rcases failure_spec pinst.providerProviderInst (.Tls13 c) with hf | ⟨e, hf, hfw⟩
        · rw [failure_eq]
          rw [show toPhase (link.Link.Tls13 c) = .Tls13 c from rfl, hf]
          try simp only [bind_ok]
          step as ⟨i, hi⟩
          try simp only [WP.spec_ok]
          have hd : u.val = [] := of_decide_eq_true hre
          rw [huv] at hd
          have := List.drop_eq_nil_iff.mp hd
          refine ⟨fun e h => none_fails hf h, by omega, Or.inl (by omega), ?_⟩
          rw [hi, Nat.add_zero]
          exact hmk _ _ _ hpi
        · rw [failure_eq]
          rw [show toPhase (link.Link.Tls13 c) = .Tls13 c from rfl, hf]
          try simp only [bind_ok]
          try simp only [WP.spec_ok]
          exact ⟨hfw, used.val, hu, hmk _ _ _ hpi⟩
      · unfold connection.Connection.error
        cases hcp : c.phase with
        | Failed e =>
          simp only [bind_ok, core.option.Option.is_none, Option.isNone, Bool.false_eq_true,
            ↓reduceIte, link.failure, connection.Connection.error, hcp]
          try simp only [WP.spec_ok]
          exact ⟨hcp, used.val, hu, hmk _ _ _ hpi⟩
        | Live st =>
          simp only [bind_ok, core.option.Option.is_none, Option.isNone, ↓reduceIte]
          apply WP.spec_bind (in13_spec (X := L13) (cfg12 := cfg12) (auth := auth) (hV := hV) (hD := hD) law hpi u)
          rintro ⟨r, c1⟩ hy
          try simp only [uncurry_apply_pair]
          cases r with
          | Ok val =>
            obtain ⟨-, k1, k2, k3⟩ := hy
            rw [take_more _ _ _ _ _ huv] at k3
            rw [branch_ok]
            simp only [bind_ok]
            rw [failure_eq, show toPhase (link.Link.Tls13 c1) = .Tls13 c1 from rfl]
            rcases failure_spec pinst.providerProviderInst (.Tls13 c1) with hf | ⟨e, hf, hfw⟩
            · rw [hf]
              try simp only [bind_ok]
              have htl : u.val.length = data.val.length - used.val := by rw [huv, List.length_drop]
              step as ⟨i, hi⟩
              try simp only [WP.spec_ok]
              refine ⟨fun e h => none_fails hf h, by omega, ?_, ?_⟩
              · rcases k2 with k2 | k2
                · exact Or.inl (by omega)
                · exact Or.inr k2
              · rw [hi]
                exact hmk (.Tls13 c1) _ _ k3
            · rw [hf]
              try simp only [bind_ok]
              try simp only [WP.spec_ok]
              have htl : u.val.length = data.val.length - used.val := by rw [huv, List.length_drop]
              exact ⟨hfw, used.val + val.val, by omega, hmk (.Tls13 c1) _ _ k3⟩
          | Err e =>
            obtain ⟨k1, n, hn, k3⟩ := hy
            rw [take_more _ _ _ _ _ huv] at k3
            rw [branch_err]
            simp only [bind_ok, residual_err]
            try simp only [WP.spec_ok]
            have htl : u.val.length = data.val.length - used.val := by rw [huv, List.length_drop]
            exact ⟨k1, used.val + n, by omega, hmk (.Tls13 c1) _ _ k3⟩
        | Closed =>
          exfalso
          obtain ⟨pre, post, h2, k0, -, -, -, -, ⟨c', hd⟩ | ⟨e, he, -⟩⟩ := hpi
          · obtain ⟨st, ws, hl, -⟩ := hd.between.live
            rw [hcp] at hl; cases hl
          · rw [hcp] at he; cases he
    | Tls12 c =>
      rw [is_empty_ok]
      simp only [bind_ok]
      split_ifs with hre
      · rcases failure_spec pinst.providerProviderInst (.Tls12 c) with hf | ⟨e, hf, hfw⟩
        · rw [failure_eq]
          rw [show toPhase (link.Link.Tls12 c) = .Tls12 c from rfl, hf]
          try simp only [bind_ok]
          step as ⟨i, hi⟩
          try simp only [WP.spec_ok]
          have hd : u.val = [] := of_decide_eq_true hre
          rw [huv] at hd
          have := List.drop_eq_nil_iff.mp hd
          refine ⟨fun e h => none_fails hf h, by omega, Or.inl (by omega), ?_⟩
          rw [hi, Nat.add_zero]
          exact hmk _ _ _ hpi
        · rw [failure_eq]
          rw [show toPhase (link.Link.Tls12 c) = .Tls12 c from rfl, hf]
          try simp only [bind_ok]
          try simp only [WP.spec_ok]
          exact ⟨hfw, used.val, hu, hmk _ _ _ hpi⟩
      · unfold tls12.connection.Connection12.error
        cases hcp : c.phase with
        | Failed e =>
          simp only [bind_ok, core.option.Option.is_none, Option.isNone, Bool.false_eq_true,
            ↓reduceIte, link.failure, tls12.connection.Connection12.error, hcp]
          try simp only [WP.spec_ok]
          exact ⟨hcp, used.val, hu, hmk _ _ _ hpi⟩
        | Live st =>
          simp only [bind_ok, core.option.Option.is_none, Option.isNone, ↓reduceIte]
          apply WP.spec_bind (in12_spec (X := L13) (cfg := cfg) (auth := auth) (hV := hV) (hD := hD) law12c hpi u)
          rintro ⟨r, c1⟩ hy
          try simp only [uncurry_apply_pair]
          cases r with
          | Ok val =>
            obtain ⟨-, k1, k2, k3⟩ := hy
            rw [take_more _ _ _ _ _ huv] at k3
            rw [branch_ok]
            simp only [bind_ok]
            rw [failure_eq, show toPhase (link.Link.Tls12 c1) = .Tls12 c1 from rfl]
            rcases failure_spec pinst.providerProviderInst (.Tls12 c1) with hf | ⟨e, hf, hfw⟩
            · rw [hf]
              try simp only [bind_ok]
              have htl : u.val.length = data.val.length - used.val := by rw [huv, List.length_drop]
              step as ⟨i, hi⟩
              try simp only [WP.spec_ok]
              refine ⟨fun e h => none_fails hf h, by omega, ?_, ?_⟩
              · rcases k2 with k2 | k2
                · exact Or.inl (by omega)
                · exact Or.inr k2
              · rw [hi]
                exact hmk (.Tls12 c1) _ _ k3
            · rw [hf]
              try simp only [bind_ok]
              try simp only [WP.spec_ok]
              have htl : u.val.length = data.val.length - used.val := by rw [huv, List.length_drop]
              exact ⟨hfw, used.val + val.val, by omega, hmk (.Tls12 c1) _ _ k3⟩
          | Err e =>
            obtain ⟨k1, n, hn, k3⟩ := hy
            rw [take_more _ _ _ _ _ huv] at k3
            rw [branch_err]
            simp only [bind_ok, residual_err]
            try simp only [WP.spec_ok]
            have htl : u.val.length = data.val.length - used.val := by rw [huv, List.length_drop]
            exact ⟨k1, used.val + n, by omega, hmk (.Tls12 c1) _ _ k3⟩
        | Closed =>
          exfalso
          obtain ⟨L, z, W, hs0, r, -, -, -, -, -, -, o0, l0, ⟨c', hd⟩ | ⟨e, he, -⟩⟩ := hpi
          · obtain ⟨st, hl, -⟩ := hd.between.live
            rw [hcp] at hl; cases hl
          · rw [hcp] at he; cases he

end TlsClient.LinkP
