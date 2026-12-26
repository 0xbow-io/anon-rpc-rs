import TlsClientFloor.Funs
import TlsClient.Proofs.Client

/-! # The floor's provider -/

open Aeneas Aeneas.Std Result

namespace TlsClientFloor

/-- `Floor<E>`'s `Provider`. -/
abbrev floor {E : Type} (e : tls_client_floor.Entropy E) :=
  tls_client_floor.Floor.Insts.Tls_clientProviderProviderHashKeyEcdhKeyKemKey e

/-- `Floor<E>`'s `PrfProvider`, over `floor e`. -/
abbrev floorPrf {E : Type} (e : tls_client_floor.Entropy E) :=
  tls_client_floor.Floor.Insts.Tls_clientPrfPrfProviderHashKeyEcdhKeyKemKey e

theorem map_err_ok {T E F O : Type} (i : core.ops.function.FnOnce O E F) (x : T) (f : O) :
    core.result.Result.map_err i (.Ok x) f = ok (.Ok x) := rfl

theorem map_err_err {T E F O : Type} (i : core.ops.function.FnOnce O E F) (e : E) (f : O) :
    core.result.Result.map_err (T := T) i (.Err e) f = (do let y ← i.call_once f e; ok (.Err y)) :=
  rfl

end TlsClientFloor
