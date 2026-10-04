// The parts of React Native that the facade loads at run time, for tests on
// the host: an iOS platform and an event emitter that keeps its listeners.

export const Platform = { OS: "ios" };

export class NativeEventEmitter {
  static created: NativeEventEmitter[] = [];
  readonly listeners = new Map<string, (event: never) => void>();

  constructor(readonly module?: unknown) {
    NativeEventEmitter.created.push(this);
  }

  addListener(eventType: string, listener: (event: never) => void) {
    this.listeners.set(eventType, listener);
    return { remove: () => this.listeners.delete(eventType) };
  }
}
