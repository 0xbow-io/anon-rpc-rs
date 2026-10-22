// Compiled by `tsc --noEmit`: no native module parameter may admit `null` or
// `undefined` beside a number or a boolean. The legacy architecture's
// bridges carry no such value: iOS passes a number as a non-null
// `NSNumber`, and Android reads a number or boolean as a primitive.

import type { Spec } from "../src/NativeAnonRpc";

type Nullable<P> = null extends P ? true : undefined extends P ? true : false;
type Scalar<P> = [Extract<P, number | boolean>] extends [never] ? false : true;
type Unbridgeable<P> = Nullable<P> extends true ? (Scalar<P> extends true ? P : never) : never;
type UnbridgeableParameters<F> = F extends (...args: infer A) => unknown ? { [I in keyof A]: Unbridgeable<A[I]> }[number] : never;

/** The parameter types the legacy bridges cannot carry: none. */
type Offending = { [K in keyof Spec]-?: UnbridgeableParameters<Spec[K]> }[keyof Spec];

export const everyParameterBridges: [Offending] extends [never] ? true : { unbridgeable: Offending } = true;
