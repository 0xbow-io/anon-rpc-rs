// The worker presets the demo's picker offers.

import adoptersFile from "../../../../adopters.json5";

// Published workers, from the repo's adopters.json5: the same list the wallet
// integration guide shows. A preset only prefills the fields
// below; any specifier address can be pasted in by hand, which switches the
// picker to "custom".
//
// `config` is the JSON text prefilled into the config textarea — §7.1 config is
// network-defined and opaque to the harness, so this page treats it as opaque
// too: it edits and parses JSON without knowing what any key means. A worker
// with an example config gets it as its starting value; every other preset
// starts blank.
//
// `chainId` is the chain the specifier is published on, so the chain the
// bootstrap RPC must answer for; "custom" and "local" have none and leave that
// field alone. It says nothing about the worker RPC: a worker published on a
// testnet can still watch a mainnet balance.
export type Preset = {
  id: string;
  label: string;
  specifier: string;
  chainId?: number;
  config: string;
  note?: string;
  configNote?: string;
};

type KnownWorker = {
  id: string;
  label: string;
  specifier: string;
  chainId?: number;
  note?: string;
  exampleConfig?: unknown;
  exampleConfigNote?: string;
};

/**
 * JSON.stringify(value, null, 2), except that an array of primitives stays on
 * one line. Plain stringify explodes `["…"]` across three lines, turning a
 * one-key config into a five-line block that then soft-wraps in the box; this
 * prints it the way it is written by hand in adopters.json5.
 */
function prettyJson(value: unknown, indent = ""): string {
  const inner = indent + "  ";
  if (Array.isArray(value)) {
    if (value.length === 0) return "[]";
    if (value.every((v) => v === null || typeof v !== "object")) {
      return `[${value.map((v) => JSON.stringify(v)).join(", ")}]`;
    }
    return `[\n${value.map((v) => inner + prettyJson(v, inner)).join(",\n")}\n${indent}]`;
  }
  if (value !== null && typeof value === "object") {
    const entries = Object.entries(value);
    if (entries.length === 0) return "{}";
    const body = entries
      .map(([k, v]) => `${inner}${JSON.stringify(k)}: ${prettyJson(v, inner)}`)
      .join(",\n");
    return `{\n${body}\n${indent}}`;
  }
  // undefined has no JSON form; a config carrying one is malformed either way.
  return JSON.stringify(value) ?? "null";
}

// The chains a preset may be published on, each with public RPCs probed in
// order to prefill the RPC fields (all CORS-open). Availability shifts, hence
// the probe rather than a hardcode.
export const CHAINS: Record<number, { name: string; testnet?: boolean; rpcs: string[] }> = {
  1: {
    name: "mainnet",
    rpcs: [
      "https://public-eth.nownodes.io",
      "https://eth.drpc.org",
      "https://1rpc.io/eth",
      "https://cloudflare-eth.com",
      "https://ethereum-rpc.publicnode.com",
    ],
  },
  11155111: {
    name: "Sepolia",
    testnet: true,
    rpcs: [
      "https://rpc.sepolia.ethpandaops.io",
      "https://sepolia.drpc.org",
      "https://1rpc.io/sepolia",
      "https://sepolia.gateway.tenderly.co",
      "https://ethereum-sepolia-rpc.publicnode.com",
    ],
  },
};

export const PRESETS: Preset[] = [
  ...(adoptersFile.workers as KnownWorker[]).map((w) => ({
    id: w.id,
    label: w.label,
    specifier: w.specifier,
    chainId: w.chainId ?? 1,
    config: w.exampleConfig === undefined ? "" : prettyJson(w.exampleConfig),
    note: w.note,
    configNote: w.exampleConfigNote,
  })),
  {
    id: "custom",
    label: "Custom: paste a specifier",
    specifier: "",
    config: "",
    note: "Any IWorkerSpecifier address. Add whatever config that worker expects, if any.",
  },
  {
    id: "local",
    label: "Local file: drop a bundle on this page",
    specifier: "",
    config: "",
    note: "Drag a .js worker bundle anywhere onto this page. Nothing needs publishing: the page pins its hash and builds the specifier itself.",
  },
];

export const CUSTOM = PRESETS.find((p) => p.id === "custom")!;
export const LOCAL = PRESETS.find((p) => p.id === "local")!;

export const presetById = (id: string): Preset => PRESETS.find((p) => p.id === id) ?? CUSTOM;
export const presetBySpecifier = (addr: string): Preset | undefined =>
  PRESETS.find((p) => p.specifier && p.specifier.toLowerCase() === addr.toLowerCase());
