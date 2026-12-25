import Tls.Spec.Connection12

/-!
# The TLS 1.2 client's input (RFC 5246 section 6.2)

The server's octets are whole records, section 6.2's `TLSPlaintext` and then `TLSCiphertext`, up
to its `close_notify`, after which "Any data received after a closure alert is ignored" (section
7.2.1).
-/

namespace Tls.Spec.Tls12

/-- The clients that the server's octets lead to, from the one that has sent its ClientHello. -/
inductive Run12 {K : Type} (cfg : Config12 K) : ByteArray → Conn12 → Prop where
  | start : Run12 cfg ByteArray.empty Conn12.start
  | record {b : ByteArray} {c c' : Conn12} {r : Record} (hc : Run12 cfg b c)
      (ho : c.closed = false) (hr : Receives12 cfg c r c') :
      Run12 cfg (b ++ encodeRecord r.type r.version r.fragment) c'
  | ignored {b : ByteArray} {c : Conn12} (hc : Run12 cfg b c) (ho : c.closed = true)
      (x : ByteArray) : Run12 cfg (b ++ x) c

/-- The server's octets end in a record that the client refuses with the alert `a` from session
`s`. A header that every record with it is refused for is refused with that alert as soon as it is
there: section 6.2.1's unknown types and section 6.2.3's lengths over what the read state allows,
"record_overflow" (section 7.2.2). -/
inductive Rejects12 {K : Type} (cfg : Config12 K) :
    ByteArray → Session12 → AlertDescription → Prop where
  | record {b : ByteArray} {c : Conn12} {r : Record} {s : Session12} {a : AlertDescription}
      (hc : Run12 cfg b c) (ho : c.closed = false) (hr : Refuses12 cfg c r s a) :
      Rejects12 cfg (b ++ encodeRecord r.type r.version r.fragment) s a
  | header {b : ByteArray} {c : Conn12} {type version length : Nat} {a : AlertDescription}
      (hc : Run12 cfg b c) (ho : c.closed = false) (ht : type < 2 ^ 8) (hv : version < 2 ^ 16)
      (hl : length < 2 ^ 16) (hr : ∀ x : ByteArray, x.size = length →
        Refuses12 cfg c { type := type, version := version, fragment := x } c.session a) :
      Rejects12 cfg (b ++ (u8 type ++ u16 version ++ u16 length)) c.session a

/-- The server's octets end in an alert of code `d` that ends the connection. -/
inductive Ends12 {K : Type} (cfg : Config12 K) : ByteArray → Nat → Prop where
  | record {b : ByteArray} {c : Conn12} {r : Record} {d : Nat} (hc : Run12 cfg b c)
      (ho : c.closed = false) (hr : Ended12 c r d) :
      Ends12 cfg (b ++ encodeRecord r.type r.version r.fragment) d

end Tls.Spec.Tls12
