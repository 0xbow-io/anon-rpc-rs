// Provider requests on the legacy architecture, whose module has no codegen
// event emitter and sends them as device events instead.

import type { ProviderRequest } from "../src/NativeAnonRpc";
import { NativeEventEmitter } from "./react-native";

const mockCreated: number[] = [];
const mockResponses: unknown[][] = [];

jest.mock("../src/NativeAnonRpc", () => ({
  __esModule: true,
  default: {
    createFromAddress: (workerId: number) => {
      mockCreated.push(workerId);
      return null;
    },
    ready: async () => {},
    respondProvider: (...args: unknown[]) => mockResponses.push(args),
    close: () => {},
  },
}));

import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-react-native";
import native from "../src/NativeAnonRpc";

test("provider requests arrive through the module's device events", async () => {
  const worker = new AnonRpcWorker({
    address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
    preExisting: { rpcProvider: { request: async () => "0x01" } },
  });
  await worker.ready;

  // iOS counts an event's listeners through the module that sends it.
  expect(NativeEventEmitter.created).toHaveLength(1);
  const [emitter] = NativeEventEmitter.created;
  expect(emitter!.module).toBe(native);

  const [workerId] = mockCreated;
  const request: ProviderRequest = { workerId: workerId!, requestId: 7, method: "eth_call", params: "[]" };
  emitter!.listeners.get("onProviderRequest")!(request as never);
  await new Promise((resolve) => setTimeout(resolve, 0));
  expect(mockResponses).toEqual([[workerId, 7, '{"result":"0x01"}']]);

  worker.close();
});
