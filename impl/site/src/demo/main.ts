// The balance-watcher demo: boots the anon-rpc browser harness against a
// user-supplied specifier contract and polls an address's ETH balance through
// the sandboxed worker's anonymized fetch.

import { AnonRpcWorker, type PlainValue } from "@0xbow/anon-rpc-rs-browser-harness";
import { bundleHash, type LocalWorker, localAddress, localProvider } from "./local-worker";
import { CHAINS, CUSTOM, LOCAL, PRESETS, type Preset, presetById, presetBySpecifier } from "./presets";

const SETTINGS_KEY = "anon-rpc-demo-settings";
const POLL_MS = 12_000; // ~mainnet block time
// The beacon deposit contract: a huge balance that changes constantly.
const DEFAULT_WATCH = "0x00000000219ab540356cBB839Cbe05303d7705Fa";

/**
 * Binds the demo to its markup (Demo.client.tsx), which must be in the
 * document. Returns the teardown: listeners removed, any worker closed.
 */
export function mount(): () => void {
  // Every listener is registered with this signal, so teardown is one call.
  const listening = new AbortController();
  const { signal } = listening;

  /** The bundle dropped on the page and confirmed, if any (see local-worker.ts). */
  let localWorker: LocalWorker | undefined;

  /** Whether the next start should run the dropped file rather than a chain one. */
  const usingLocalWorker = (): boolean =>
    !!localWorker && els.preset.value === "local" && els.specifier.value.trim() === localWorker.address;

  const $ = <T extends HTMLElement>(id: string): T => document.getElementById(id) as T;
  const els = {
    preset: $<HTMLSelectElement>("preset"),
    presetNote: $<HTMLParagraphElement>("preset-note"),
    bootstrap: $<HTMLInputElement>("bootstrap"),
    workerRpc: $<HTMLInputElement>("worker-rpc"),
    copy: $<HTMLButtonElement>("copy"),
    specifier: $<HTMLInputElement>("specifier"),
    config: $<HTMLTextAreaElement>("config"),
    configNote: $<HTMLParagraphElement>("config-note"),
    watch: $<HTMLInputElement>("watch"),
    toggle: $<HTMLButtonElement>("toggle"),
    pill: $<HTMLSpanElement>("pill"),
    detail: $<HTMLSpanElement>("detail"),
    balanceCard: $<HTMLDivElement>("balance-card"),
    balance: $<HTMLDivElement>("balance"),
    delta: $<HTMLDivElement>("delta"),
    checked: $<HTMLDivElement>("checked"),
    drawer: $<HTMLDivElement>("log-drawer"),
    logToggle: $<HTMLButtonElement>("log-toggle"),
    logLatest: $<HTMLSpanElement>("log-latest"),
    logCount: $<HTMLSpanElement>("log-count"),
    logClear: $<HTMLButtonElement>("log-clear"),
    log: $<HTMLDivElement>("log"),
    dropVeil: $<HTMLDivElement>("drop-veil"),
    confirmVeil: $<HTMLDivElement>("confirm-veil"),
    confirmName: $<HTMLElement>("confirm-name"),
    confirmSize: $<HTMLElement>("confirm-size"),
    confirmHash: $<HTMLElement>("confirm-hash"),
    confirmCancel: $<HTMLButtonElement>("confirm-cancel"),
    confirmRun: $<HTMLButtonElement>("confirm-run"),
  };

  /* --- the drop flow -------------------------------------------------------
     Dragging anything over the page raises a target; dropping a file hashes it
     and asks. Accepting is a separate click because accepting means running
     someone's code — the sandbox makes that safe for this page, not safe in
     general. */

  /** The file waiting on a decision. Cleared whichever way the answer goes. */
  let pending: { name: string; bytes: Uint8Array; hash: string } | undefined;

  let dragDepth = 0; // dragenter/dragleave fire per child; count rather than toggle

  function showDropTarget(on: boolean): void {
    els.dropVeil.hidden = !on;
  }

  window.addEventListener("dragenter", (e) => {
    if (!e.dataTransfer?.types.includes("Files")) return;
    dragDepth++;
    showDropTarget(true);
  }, { signal });
  window.addEventListener("dragleave", () => {
    if (--dragDepth <= 0) {
      dragDepth = 0;
      showDropTarget(false);
    }
  }, { signal });
  window.addEventListener("dragover", (e) => {
    if (e.dataTransfer?.types.includes("Files")) e.preventDefault(); // or the browser navigates
  }, { signal });
  window.addEventListener("drop", (e) => {
    const file = e.dataTransfer?.files?.[0];
    if (!file) return;
    e.preventDefault(); // otherwise the browser opens the file and loses the page
    dragDepth = 0;
    showDropTarget(false);
    void offerFile(file);
  }, { signal });

  async function offerFile(file: File): Promise<void> {
    const bytes = new Uint8Array(await file.arrayBuffer());
    if (!bytes.length) {
      setStatus("error", `${file.name} is empty`);
      return;
    }
    pending = { name: file.name, bytes, hash: bundleHash(bytes) };
    els.confirmName.textContent = file.name;
    els.confirmSize.textContent = `${bytes.length.toLocaleString("en-US")} bytes`;
    els.confirmHash.textContent = pending.hash;
    els.confirmVeil.hidden = false;
    els.confirmRun.focus();
  }

  function dismissConfirm(): void {
    pending = undefined;
    els.confirmVeil.hidden = true;
  }

  els.confirmCancel.addEventListener("click", dismissConfirm, { signal });
  document.addEventListener("keydown", (e) => {
    if (e.key === "Escape" && !els.confirmVeil.hidden) dismissConfirm();
  }, { signal });

  els.confirmRun.addEventListener("click", () => {
    if (!pending) return;
    const { name, bytes, hash } = pending;
    dismissConfirm();

    // Whatever was running belongs to the previous choice.
    if (running) stop();
    // Revoking the old URL matters: a blob: URL pins its bytes in memory for
    // the life of the document, so dropping ten files would hold ten bundles.
    if (localWorker) URL.revokeObjectURL(localWorker.url);

    localWorker = {
      name,
      bytes,
      hash,
      url: URL.createObjectURL(new Blob([bytes as BufferSource], { type: "text/javascript" })),
      address: localAddress(hash),
    };

    els.preset.value = LOCAL.id;
    els.specifier.value = localWorker.address;
    renderPreset(LOCAL);
    setStatus("idle", `${name} ready. Press Start watching.`);
  }, { signal });

  /* --- §13 log drawer ------------------------------------------------------
     Two sources, one stream: this page's lifecycle events and the worker's §13
     log calls, pulled with worker.acceptLog(). The source column is what makes
     the demo's point visible — the "worker" rows were produced by hash-pinned
     code inside the sandbox, and they arrive here because the host asked for
     them, not because the harness decided where to put them. */

  type LogLevel = "debug" | "info" | "warn" | "error";

  /** Rows kept in the DOM. The harness retains its own; this is just the view. */
  const LOG_ROWS = 500;

  let logCount = 0;
  let logStart = Date.now();

  function logLine(source: "demo" | "worker", level: LogLevel, msg: string): void {
    // Pinned-to-bottom is checked BEFORE appending: a reader who has scrolled up
    // to look at something is not helped by being yanked back down.
    const pinned = els.log.scrollHeight - els.log.scrollTop - els.log.clientHeight < 24;

    const row = document.createElement("div");
    row.className = `log-row log-${level}`;
    const at = document.createElement("span");
    at.className = "log-at";
    at.textContent = `+${((Date.now() - logStart) / 1000).toFixed(1)}s`;
    const src = document.createElement("span");
    src.className = `log-src ${source}`;
    src.textContent = source;
    const text = document.createElement("span");
    text.className = "log-msg";
    // textContent, not innerHTML: worker log arguments are strings chosen by
    // the bundle, and the bundle is exactly the code this page does not trust
    // with its DOM.
    text.textContent = msg;
    row.append(at, src, text);
    els.log.appendChild(row);

    while (els.log.children.length > LOG_ROWS) els.log.removeChild(els.log.firstChild!);
    if (pinned) els.log.scrollTop = els.log.scrollHeight;

    els.logLatest.textContent = msg;
    els.logCount.textContent = String(++logCount);
  }

  els.logToggle.addEventListener("click", () => {
    const open = els.drawer.classList.toggle("open");
    els.logToggle.setAttribute("aria-expanded", String(open));
    if (open) els.log.scrollTop = els.log.scrollHeight;
  }, { signal });

  els.logClear.addEventListener("click", () => {
    els.log.replaceChildren();
    logCount = 0;
    els.logCount.textContent = "0";
    els.logLatest.textContent = "cleared";
  }, { signal });

  /**
   * Drain the worker's §13 entries into the drawer until it closes.
   *
   * One pump per worker. `acceptLog` rejects when the worker fails or is closed
   * — after yielding whatever it still held, which is why a failed boot leaves
   * its explanation in the drawer rather than only in the status line.
   */
  function pumpWorkerLogs(w: AnonRpcWorker): void {
    void (async () => {
      for (;;) {
        let entry;
        try {
          entry = await w.acceptLog();
        } catch {
          return;
        }
        if (worker !== w) return; // a later worker owns the drawer now
        logLine("worker", entry.level, entry.args.map(renderLogArg).join(" "));
      }
    })();
  }

  /** A §13 LogArg as one readable token. Bytes are described, not dumped. */
  function renderLogArg(a: unknown): string {
    if (typeof a === "string") return a;
    if (a instanceof Uint8Array) return `<${a.byteLength} bytes>`;
    try {
      return JSON.stringify(a) ?? String(a);
    } catch {
      return String(a);
    }
  }

  /* --- settings persistence --- */

  type Settings = {
    bootstrap: string;
    workerRpc: string;
    specifier: string;
    config: string;
    watch: string;
    // Which preset the picker shows. Persisted but not one of `fields` below: it
    // backs a <select>, and the specifier address is what actually decides it.
    preset?: string;
    // Proven bootstrap URLs by chain id, so switching between presets on
    // different chains brings back the one that worked there. `bootstrap` above
    // is whichever of these was proven last.
    bootstraps?: Record<string, string>;
  };
  // The text controls, in the order they appear (the config one is a textarea, but
  // .value and .disabled are all this needs). Driven generically for prefill and
  // for disabling while the watcher runs.
  const fields = ["bootstrap", "workerRpc", "specifier", "config", "watch"] as const;

  function readSaved(): Partial<Settings> {
    try {
      return JSON.parse(localStorage.getItem(SETTINGS_KEY) ?? "{}");
    } catch {
      return {}; // corrupted settings: start fresh
    }
  }

  function persist(patch: Partial<Settings>): void {
    localStorage.setItem(SETTINGS_KEY, JSON.stringify({ ...readSaved(), ...patch }));
  }

  /* --- preset picker --- */

  for (const p of PRESETS) {
    const opt = document.createElement("option");
    opt.value = p.id;
    const chain = p.chainId === undefined ? undefined : CHAINS[p.chainId];
    opt.textContent = chain?.testnet ? `${p.label} (${chain.name} testnet)` : p.label;
    els.preset.append(opt);
  }

  /** Show the notes that belong to the selected preset. */
  function renderPreset(p: Preset): void {
    if (p.id === LOCAL.id && localWorker) {
      // The file IS the note: nothing published says what this worker is, so
      // the page shows the two things that identify it.
      els.presetNote.className = "field-note local-note";
      els.presetNote.textContent = "";
      els.presetNote.append(
        `${localWorker.name}: ${localWorker.bytes.length.toLocaleString("en-US")} bytes, pinned to `,
      );
      const h = document.createElement("span");
      h.className = "hash";
      h.textContent = localWorker.hash;
      els.presetNote.append(h);
      els.configNote.textContent = p.configNote ?? "";
      return;
    }
    els.presetNote.className = "field-note";
    els.presetNote.textContent = p.note ?? "";
    // Only a caveat about the example config, if the entry carries one; the
    // generic "what this field is" hint is static in the markup.
    els.configNote.textContent = p.configNote ?? "";
  }

  /* --- bootstrap RPC per chain ---
     The bootstrap RPC reads the specifier, so it has to be on the chain the
     specifier is published on. The field tracks which chain it was filled for;
     moving to a preset on another chain swaps in the URL proven there, or probes
     for one. */

  /** Chain the bootstrap field holds a URL for. Legacy saves were all mainnet. */
  let bootstrapChain: number | undefined = (() => {
    const s = readSaved();
    if (!s.bootstrap) return undefined;
    const hit = Object.entries(s.bootstraps ?? {}).find(([, url]) => url === s.bootstrap);
    return hit ? Number(hit[0]) : 1;
  })();

  /** The first public RPC on `chainId` that answers as that chain. */
  async function probeRpc(chainId: number): Promise<string | undefined> {
    const want = "0x" + chainId.toString(16);
    for (const url of CHAINS[chainId]?.rpcs ?? []) {
      if (signal.aborted) return undefined;
      try {
        const resp = await fetch(url, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: '{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}',
          signal: AbortSignal.any([signal, AbortSignal.timeout(4000)]),
        });
        const body = (await resp.json()) as { result?: string };
        if (body.result === want) return url;
      } catch {
        // endpoint down or slow: try the next one
      }
    }
    return undefined;
  }

  /**
   * Probe for an RPC on `chainId` into an empty field, unless the user has
   * started typing meanwhile or, for the bootstrap field, moved to a preset on
   * another chain.
   */
  const placeholders = new Map<HTMLInputElement, { original: string; probe: number }>();
  async function prefill(input: HTMLInputElement, chainId: number): Promise<void> {
    // Overlapping probes on one field (a preset switch mid-probe) restore the
    // field's own placeholder, and only the latest probe restores it.
    const state = placeholders.get(input) ?? { original: input.placeholder, probe: 0 };
    placeholders.set(input, state);
    const probe = ++state.probe;
    input.placeholder = `checking public ${CHAINS[chainId].name} RPCs…`;
    try {
      const url = await probeRpc(chainId);
      const stale = input === els.bootstrap && bootstrapChain !== chainId;
      if (url && !input.value && !stale && !signal.aborted) input.value = url;
    } finally {
      if (probe === state.probe) input.placeholder = state.original;
    }
  }

  /** Point the bootstrap field at `chainId`, if it is not already there. */
  function useChain(chainId: number): void {
    if (chainId === bootstrapChain && els.bootstrap.value) return;
    bootstrapChain = chainId;
    syncCopy();
    els.bootstrap.value = readSaved().bootstraps?.[chainId] ?? "";
    if (!els.bootstrap.value) void prefill(els.bootstrap, chainId);
  }

  /** Adopt a preset: fill the fields it prescribes, then re-render. */
  function applyPreset(p: Preset): void {
    if (p.id === LOCAL.id) {
      // Nothing to prefill: the dropped file supplies both, and picking this
      // entry with no file is an invitation to drop one.
      els.specifier.value = localWorker?.address ?? "";
      persist({ preset: p.id });
      renderPreset(p);
      return;
    }
    if (p.specifier) {
      els.specifier.value = p.specifier;
      persist({ specifier: p.specifier });
    }
    if (p.chainId !== undefined) useChain(p.chainId);
    // Always assigned, blank included: switching preset must not leave the
    // previous worker's config behind for this one to be started with.
    els.config.value = p.config;
    persist({ config: p.config, preset: p.id });
    renderPreset(p);
  }

  const saved = readSaved();
  for (const f of fields) els[f].value = saved[f] ?? "";
  if (!els.watch.value) els.watch.value = DEFAULT_WATCH;

  // Arriving from a link that names a worker — the /adopters/ directory links
  // every entry here as `?worker=<id>` — that choice wins over restored settings:
  // following the link is the more recent statement of intent. An id that isn't
  // known is ignored rather than landing on "custom".
  const linked = new URLSearchParams(location.search).get("worker");
  const linkedPreset = linked ? PRESETS.find((p) => p.id === linked) : undefined;

  // Otherwise the specifier address is the source of truth for which preset is
  // showing: a pasted address that matches a known one selects it, anything else
  // is custom. That keeps the picker honest when settings are restored or
  // hand-edited.
  const initial =
    linkedPreset ??
    (els.specifier.value
      ? (presetBySpecifier(els.specifier.value) ?? CUSTOM)
      : presetById(saved.preset ?? PRESETS[0].id));
  els.preset.value = initial.id;
  if (linkedPreset || !els.specifier.value) applyPreset(initial);
  else {
    renderPreset(initial);
    if (initial.chainId !== undefined) useChain(initial.chainId);
  }

  els.preset.addEventListener("change", () => applyPreset(presetById(els.preset.value)), { signal });

  // Specifier, config and watch address persist as typed. The RPC URLs
  // deliberately do NOT: they are only saved once proven — bootstrap when a
  // worker boots through it, worker RPC when a balance query succeeds — so a typo
  // never becomes the sticky default.
  els.specifier.addEventListener("input", () => {
    const addr = els.specifier.value.trim();
    persist({ specifier: addr });
    // Hand-editing away from a preset's address is a switch to custom.
    const match = presetBySpecifier(addr) ?? CUSTOM;
    if (match.id !== els.preset.value) {
      els.preset.value = match.id;
      persist({ preset: match.id });
      renderPreset(match);
      if (match.chainId !== undefined) useChain(match.chainId);
    }
  }, { signal });
  els.config.addEventListener("input", () => persist({ config: els.config.value }), { signal });
  els.watch.addEventListener("input", () => persist({ watch: els.watch.value.trim() }), { signal });

  // The watched balance lives on mainnet, so a bootstrap URL for a public
  // testnet (Nox's Sepolia) does not serve as the worker RPC. A local chain's
  // does: there the balance is local too.
  function syncCopy(): void {
    const chain = bootstrapChain === undefined ? undefined : CHAINS[bootstrapChain];
    els.copy.disabled = !!chain?.testnet;
    els.copy.title = chain?.testnet ? `The bootstrap RPC is on ${chain.name}; the worker RPC needs mainnet.` : "";
  }
  syncCopy();
  els.copy.addEventListener("click", () => {
    els.workerRpc.value = els.bootstrap.value;
  }, { signal });

  // Nothing proven yet: probe the public lists rather than leave the RPC fields
  // blank. The bootstrap field follows the preset's chain (custom gets mainnet);
  // the worker RPC is mainnet whichever worker is picked, since that is where
  // the watched balance lives.
  if (!els.bootstrap.value) useChain(bootstrapChain ?? presetById(els.preset.value).chainId ?? 1);
  if (!els.workerRpc.value) void prefill(els.workerRpc, 1);

  /* --- status --- */

  type State = "idle" | "boot" | "ready" | "live" | "error";

  function setStatus(state: State, detail: string): void {
    els.pill.className = `pill ${state === "idle" ? "" : state}`;
    els.pill.textContent =
      { idle: "idle", boot: "starting", ready: "ready", live: "watching", error: "error" }[state];
    els.detail.textContent = detail;
  }

  /* --- balance formatting --- */

  const WEI = 10n ** 18n;

  function formatEth(wei: bigint, maxDecimals = 6): string {
    const neg = wei < 0n;
    const abs = neg ? -wei : wei;
    const whole = (abs / WEI).toLocaleString("en-US");
    const frac = (abs % WEI).toString().padStart(18, "0").slice(0, maxDecimals).replace(/0+$/, "");
    return `${neg ? "−" : ""}${whole}${frac ? "." + frac : ""}`;
  }

  /* --- watcher --- */

  let worker: AnonRpcWorker | undefined;
  let timer: number | undefined;
  let lastBalance: bigint | undefined;
  let running = false;

  function jsonRpc(fetchImpl: typeof fetch, url: string) {
    let id = 0;
    return async (method: string, params: unknown[]): Promise<unknown> => {
      const resp = await fetchImpl(url, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: ++id, method, params }),
      });
      if (!resp.ok) throw new Error(`HTTP ${resp.status} from ${new URL(url).host}`);
      const body = (await resp.json()) as { result?: unknown; error?: { message?: string } };
      if (body.error) throw new Error(body.error.message ?? "RPC error");
      return body.result;
    };
  }

  function validate(): Settings {
    const s = Object.fromEntries(fields.map((f) => [f, els[f].value.trim()])) as unknown as Settings;
    const isUrl = (u: string) => /^https?:\/\//.test(u);
    const isAddr = (a: string) => /^0x[0-9a-fA-F]{40}$/.test(a);
    if (els.preset.value === LOCAL.id && !localWorker) {
      throw new Error("drop a .js worker bundle onto this page first");
    }
    if (usingLocalWorker()) {
      // No bootstrap RPC is needed or wanted: §4's two reads are answered from
      // memory, so a local run touches no chain at all. Demanding a URL it
      // would never call would be theatre.
      if (!isUrl(s.workerRpc)) throw new Error("worker RPC URL must be http(s)");
      if (!isAddr(s.watch)) throw new Error("watch address must be a 0x… address");
      parseConfig(s.config);
      return s;
    }
    if (!isUrl(s.bootstrap)) throw new Error("bootstrap RPC URL must be http(s)");
    if (!isUrl(s.workerRpc)) throw new Error("worker RPC URL must be http(s)");
    if (!isAddr(s.specifier)) throw new Error("specifier must be a 0x… address");
    if (!isAddr(s.watch)) throw new Error("watch address must be a 0x… address");
    // Called for its throw: unparseable JSON would otherwise surface as an opaque
    // worker startup failure much later. The value itself is taken at boot.
    parseConfig(s.config);
    return s;
  }

  /**
   * Worker config (§7.1) as the textarea holds it. The demo never inspects the
   * contents — the field is network-defined and the harness passes it through
   * untouched — so JSON validity is the only thing checked here. Blank means the
   * worker is started with no config at all, not with an empty object.
   */
  function parseConfig(text: string): PlainValue {
    if (!text.trim()) return undefined;
    try {
      return JSON.parse(text) as PlainValue; // JSON is always a §9.4 plain value
    } catch (e) {
      throw new Error(`config must be valid JSON: ${(e as Error).message}`);
    }
  }

  async function tick(s: Settings): Promise<void> {
    if (!worker || !running) return;
    const t0 = Date.now();
    // In-flight: stay "ready" until the first balance lands, "watching" after.
    setStatus(
      lastBalance === undefined ? "ready" : "live",
      `eth_getBalance in flight through the worker…`,
    );
    try {
      const call = jsonRpc(worker.fetch, s.workerRpc);
      const result = await call("eth_getBalance", [s.watch, "latest"]);
      if (!running) return; // stopped while the request was in flight
      const wei = BigInt(result as string);

      // The worker RPC answered a real query: it has earned persistence.
      persist({ workerRpc: s.workerRpc });

      els.balanceCard.style.display = "block";
      els.balance.innerHTML = `${formatEth(wei)} <span class="unit">ETH</span>`;
      els.checked.textContent = `last checked ${new Date().toLocaleTimeString()}`;

      if (lastBalance !== undefined && wei !== lastBalance) {
        const diff = wei - lastBalance;
        const up = diff > 0n;
        els.delta.textContent = `${up ? "+" : "−"}${formatEth(diff < 0n ? -diff : diff, 8)} ETH`;
        els.delta.className = up ? "up" : "down";
        els.balance.classList.add(up ? "flash-up" : "flash-down");
        setTimeout(() => els.balance.classList.remove("flash-up", "flash-down"), 2500);
      }
      lastBalance = wei;
      logLine("demo", "info", `eth_getBalance OK in ${Date.now() - t0} ms: ${formatEth(wei)} ETH`);
      setStatus(
        "live",
        `request OK in ${Date.now() - t0} ms; next poll in ${POLL_MS / 1000} s`,
      );
    } catch (e) {
      if (!running) return; // stop() rejected the in-flight request: not an error
      logLine("demo", "error", `eth_getBalance failed after ${Date.now() - t0} ms: ${(e as Error).message}`);
      // Keep polling: a transient RPC failure should not stop the watcher.
      setStatus(
        "error",
        `balance query failed after ${Date.now() - t0} ms: ${(e as Error).message}; retrying in ${POLL_MS / 1000} s`,
      );
    }
  }

  async function start(): Promise<void> {
    let s: Settings;
    try {
      s = validate();
    } catch (e) {
      setStatus("error", (e as Error).message);
      return;
    }

    running = true;
    els.toggle.textContent = "Stop";
    for (const f of fields) els[f].disabled = true;
    els.copy.disabled = true;
    els.preset.disabled = true;
    lastBalance = undefined;
    els.delta.textContent = "";
    els.delta.className = "";

    const local = usingLocalWorker() ? localWorker : undefined;
    setStatus(
      "boot",
      local ? "verifying keccak256 of the dropped file…" : "reading specifier, fetching bundle, verifying keccak256…",
    );
    logStart = Date.now();
    logLine(
      "demo",
      "info",
      local
        ? `starting ${local.name}: local specifier ${local.address}, pinned to ${local.hash}`
        : `starting: specifier ${s.specifier} via ${new URL(s.bootstrap).host}`,
    );

    const bootstrapCall = local ? undefined : jsonRpc(fetch, s.bootstrap);

    // Ask the bootstrap RPC which chain it is on before the specifier read does.
    // A preset on another chain would otherwise fail as an opaque revert from an
    // address with no contract, and the answer keys the URL's persistence below.
    let chainId: number | undefined;
    if (bootstrapCall) {
      const want = presetById(els.preset.value).chainId;
      try {
        chainId = Number(await bootstrapCall("eth_chainId", []));
      } catch (e) {
        if (!running) return;
        logLine("demo", "error", `bootstrap RPC unreachable: ${(e as Error).message}`);
        setStatus("error", `bootstrap RPC unreachable: ${(e as Error).message}`);
        stop(true);
        return;
      }
      if (!running) return; // stopped while asking
      if (want !== undefined && chainId !== want) {
        const msg =
          `bootstrap RPC is on chain ${chainId}, but this worker is published on ` +
          `${CHAINS[want]?.name ?? "chain"} (${want})`;
        logLine("demo", "error", msg);
        setStatus("error", msg);
        stop(true);
        return;
      }
    }
    worker = new AnonRpcWorker({
      address: local ? local.address : s.specifier,
      config: parseConfig(s.config),
      // The harness repeats the check above for itself, failing closed.
      ...(local ? {} : { specifierChainId: presetById(els.preset.value).chainId }),
      preExisting: {
        rpcProvider: local
          ? localProvider(local)
          : {
              request: ({ method, params }) => bootstrapCall!(method, (params as unknown[]) ?? []),
            },
      },
    });

    pumpWorkerLogs(worker);

    const t0 = Date.now();
    try {
      await worker.ready;
    } catch (e) {
      // Logged as well as shown: the status line holds one message, and the
      // worker's own last lines are sitting right above this one in the drawer.
      logLine("demo", "error", `worker failed to start: ${(e as Error).message}`);
      setStatus("error", `worker failed to start: ${(e as Error).message}`);
      stop(true);
      return;
    }
    logLine("demo", "info", `worker ready in ${Date.now() - t0} ms: bundle hash verified, running in the sandbox`);
    if (!running) return; // stopped while booting

    // A worker booted through this bootstrap RPC: it has earned persistence.
    // A local run used none, so there is nothing to have earned it.
    if (!local) {
      persist({
        bootstrap: s.bootstrap,
        bootstraps: { ...readSaved().bootstraps, [chainId!]: s.bootstrap },
      });
    }

    // `worker.ready` fulfilled: the hash-verified bundle is running in the
    // sandbox. tick() takes over the status from its first in-flight request.
    setStatus("ready", "worker ready: bundle verified and running in the sandbox");
    void tick(s);
    timer = window.setInterval(() => void tick(s), POLL_MS);
  }

  function stop(keepStatus = false): void {
    if (running) logLine("demo", "info", "stopped: worker closed");
    running = false;
    if (timer !== undefined) clearInterval(timer);
    timer = undefined;
    worker?.close();
    worker = undefined;
    els.toggle.textContent = "Start watching";
    for (const f of fields) els[f].disabled = false;
    els.copy.disabled = false;
    els.preset.disabled = false;
    if (!keepStatus) setStatus("idle", "");
  }

  els.toggle.addEventListener("click", () => (running ? stop() : void start()), { signal });

  return () => {
    listening.abort();
    if (running) stop();
    if (localWorker) URL.revokeObjectURL(localWorker.url);
    // The markup outlives a remount under React's StrictMode.
    els.preset.replaceChildren();
  };
}
