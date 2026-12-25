/-
A client's tor1 stack with an onion-service layer as a virtual hop past its relay hops, from
tor-spec and rend-spec-v3.

- rend-spec-v3, "Encryption handshake: hs-ntor" (`introduction-protocol.md`,
  `#NTOR-WITH-EXTRA-DATA`): the keys the client and the service share are used "as if they were
  a hop" of the circuit, the hop past the last relay. So the virtual hop is hop `n` of a circuit
  of `n` relay hops.
- tor-spec, "Routing relay cells" (`routing-relay-cells.md`, `#routing-from-the-origin`): a cell
  for the virtual hop is sealed and encrypted at the virtual hop (`Spec.HsLayer.originate`), then
  encrypted by relay hops `n - 1`, …, `0` in that order; every relay hop advances its cipher by the
  cell's length and no relay hop's running digest changes (`wrapV`). A cell for a relay hop is
  `Tor1.wrap` and leaves the virtual hop alone.
- `#routing-to-the-origin`: the client decrypts a cell with relay hops `0`, `1`, … and stops at
  the first that recognizes it (`Tor1.peel`); when none does, the virtual hop decrypts what they
  left and checks for recognition (`Spec.HsLayer.decrypt`), and a cell it recognizes is from hop
  `n` (`peelV`).
-/
import AnonRpcTor.Spec.Tor1Stack
import AnonRpcTor.Spec.HsLayer

namespace AnonRpcTor.Spec.Tor1

/-- Originating a cell for hop `k` of the relay hops `hops` with the virtual hop `V` after them:
the tag, the encrypted body, the relay hops' states and the virtual hop's state. `none` when
there is no hop `k`. -/
def wrapV (hops : List Hop) (V : Layer) (k : Nat) (b : List Nat) :
    Option (List Nat × List Nat × List Hop × Layer) :=
  match wrap hops k b with
  | some (t, out, hs') => some (t, out, hs', V)
  | none =>
    if k = hops.length then
      let (t, b1, V') := HsLayer.originate V b
      some (t, downThrough hops hops.length b1, advFirst b.length hops.length hops, V')
    else none

/-- Receiving a cell through the relay hops `hops` and then the virtual hop `V`: the recognizing
hop and its tag, the body as the last hop to decrypt it left it, the relay hops' states and the
virtual hop's state. -/
def peelV (hops : List Hop) (V : Layer) (b : List Nat) :
    Option (Nat × List Nat) × List Nat × List Hop × Layer :=
  match peel hops b with
  | (some p, b1, hs') => (some p, b1, hs', V)
  | (none, b1, hs') =>
    let (o, b2, V') := HsLayer.decrypt V b1
    (o.map fun t => (hops.length, t), b2, hs', V')

end AnonRpcTor.Spec.Tor1
