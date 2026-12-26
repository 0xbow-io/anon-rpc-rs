// Runs the example app's conformance cases on a simulator or emulator and
// checks the results the app reports.
//
//   node check.mjs ios <app path> <simulator id>
//   node check.mjs android <apk path> <emulator serial>
//
// The case that needs the live Tor network runs only with ANON_RPC_LIVE=1.
//
// Run it from the directory of the app under test: this example, or
// example-legacy, which runs the same cases on the legacy architecture.
// Serves the fixtures and the local endpoints on port 8765, starts that
// app's Metro for the debug build, installs the app fresh, launches it, and
// waits for its report.

import { execFileSync, spawn } from "node:child_process";
import { readFileSync } from "node:fs";
import { createServer } from "node:http";

const [platform, app, device] = process.argv.slice(2);
const live = process.env.ANON_RPC_LIVE === "1";
const bundleId = "anonrpc.example";
const fixture = (name) => readFileSync(new URL(`../../../crates/anon-rpc/src/tests/fixtures/${name}`, import.meta.url));
const fixtures = Object.fromEntries(["header-cases.json"].map((name) => [`/${name}`, fixture(name)]));

/**
 * Answers with the header fields the request carried, as a JSON body, minus
 * `host` and `x-respond`, and with the response fields `x-respond` holds.
 */
function echo(request, response) {
  const pairs = [];
  for (let index = 0; index + 1 < request.rawHeaders.length; index += 2) {
    pairs.push([request.rawHeaders[index].toLowerCase(), request.rawHeaders[index + 1]]);
  }
  const respond = pairs.find(([name]) => name === "x-respond");
  const body = JSON.stringify(pairs.filter(([name]) => name !== "host" && name !== "x-respond"));
  response.sendDate = false;
  response.shouldKeepAlive = false;
  const fields = respond ? JSON.parse(respond[1]) : [];
  response.writeHead(200, [...fields, ["content-length", String(Buffer.byteLength(body))]].flat());
  response.end(body);
}

/** Requests to /hold/<name> that are never answered, by name. */
const holds = new Map();
function hold(name) {
  if (!holds.has(name)) {
    let arrived;
    const entry = { arrived: new Promise((resolve) => (arrived = resolve)), closed: undefined };
    entry.arrive = (socket) => {
      entry.closed = new Promise((resolve) => socket.on("close", resolve));
      arrived();
    };
    holds.set(name, entry);
  }
  return holds.get(name);
}
let report;
const reported = new Promise((resolve) => (report = resolve));

const server = createServer((request, response) => {
  const [, kind, name] = request.url.split("/");
  switch (kind) {
    case "hold":
      // Never answered; the client's cancellation closes the connection.
      return hold(name).arrive(request.socket);
    case "held":
      return hold(name).arrived.then(() => response.end("held"));
    case "hold-closed":
      return hold(name)
        .arrived.then(() =>
          Promise.race([hold(name).closed.then(() => "closed"), new Promise((r) => setTimeout(() => r("open"), 10_000))]),
        )
        .then((state) => response.end(state));
  }
  if (fixtures[request.url]) return response.end(fixtures[request.url]);
  switch (request.url) {
    case "/hello":
      return response.end("hello");
    case "/echo":
      return echo(request, response);
    case "/live":
      return response.end(live ? "1" : "0");
    case "/report": {
      let body = "";
      request.on("data", (chunk) => (body += chunk));
      return request.on("end", () => {
        response.end();
        report(JSON.parse(body));
      });
    }
    default:
      response.statusCode = 404;
      response.end();
  }
});
server.listen(8765, "127.0.0.1");

const metro = spawn("npx", ["expo", "start", "--port", "8081"], {
  cwd: process.cwd(),
  env: { ...process.env, CI: "1" },
  stdio: "ignore",
  // Its own process group, so that stopping it also stops the Metro server npx starts.
  detached: true,
});
const run = (command, ...args) => execFileSync(command, args, { stdio: "inherit" });
let failed = true;
try {
  // The debug build loads its JavaScript from Metro at launch.
  const deadline = Date.now() + 120_000;
  const metroStatus = () =>
    fetch("http://localhost:8081/status", { signal: AbortSignal.timeout(5000) }).then((r) => r.text()).catch(() => "");
  while ((await metroStatus()) !== "packager-status:running") {
    if (Date.now() > deadline) throw new Error("Metro did not start within 2 minutes");
    await new Promise((resolve) => setTimeout(resolve, 500));
  }

  if (platform === "ios") {
    try {
      run("xcrun", "simctl", "uninstall", device, bundleId);
    } catch {}
    run("xcrun", "simctl", "install", device, app);
    run("xcrun", "simctl", "launch", device, bundleId);
  } else {
    try {
      run("adb", "-s", device, "uninstall", bundleId);
    } catch {}
    run("adb", "-s", device, "install", app);
    for (const port of [8081, 8765]) run("adb", "-s", device, "reverse", `tcp:${port}`, `tcp:${port}`);
    run("adb", "-s", device, "shell", "am", "start", "-n", `${bundleId}/.MainActivity`);
  }

  const timeout = new Promise((_, reject) => setTimeout(() => reject(new Error("no report within 5 minutes")), 300_000));
  const results = await Promise.race([reported, timeout]);
  for (const { name, ok, detail } of results) console.log(`${ok ? "PASS" : "FAIL"} ${name}: ${detail}`);
  failed = results.length === 0 || results.some((result) => !result.ok);
  console.log(failed ? "check failed" : `all ${results.length} cases passed`);
} catch (error) {
  console.error(error);
} finally {
  // Metro's process group may have exited on its own.
  try {
    process.kill(-metro.pid);
  } catch (error) {
    if (error.code !== "ESRCH") throw error;
  }
  server.close();
  process.exit(failed ? 1 : 0);
}
