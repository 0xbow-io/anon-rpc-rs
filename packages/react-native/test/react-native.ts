// The part of React Native that the package loads at run time, for tests on
// the host: a registry with one native module, whose methods each test sets.

export const nativeModule: Record<string, unknown> = {};

export const TurboModuleRegistry = { getEnforcing: () => nativeModule };
