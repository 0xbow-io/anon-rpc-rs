"use client";

// The balance-watcher demo's markup. Its behaviour is main.ts, which binds to
// these elements by id once they are in the document.

import { useEffect } from "react";
import { size } from "virtual:anon-rpc-demo-extension";
import "../site.css";

export function Demo() {
  useEffect(() => {
    // Imported here, not at the top: the harness is browser-only, and this
    // component is also rendered at build time.
    let unmount: (() => void) | undefined;
    let cancelled = false;
    void import("./main").then(({ mount }) => {
      if (!cancelled) unmount = mount();
    });
    return () => {
      cancelled = true;
      unmount?.();
    };
  }, []);

  return (
    <div className="anon-demo has-drawer">
      <main className="demo-main">
        <div className="demo-head">
          <div className="eyebrow">Live demo</div>
          <h1>
            Balance <span className="gradient-text">watcher</span>
          </h1>
          <p>Watch an ETH balance through a hash-pinned worker running in a null-origin sandbox.</p>
        </div>

        <div className="card">
          <h2>Connection</h2>
          <div className="field">
            <label htmlFor="preset">
              <span title="Prefills the specifier contract and any worker-specific config below" className="has-tip">
                Worker
              </span>
            </label>
            <select id="preset"></select>
            <p className="field-note" id="preset-note"></p>
          </div>
          <div className="field">
            <label htmlFor="bootstrap">
              <span title="Used once, from this page, to read the specifier contract" className="has-tip">
                Bootstrap RPC URL
              </span>
            </label>
            <input id="bootstrap" placeholder="https://ethereum-rpc.publicnode.com" spellCheck={false} />
          </div>
          <div className="field">
            <label htmlFor="worker-rpc">
              <span title="The endpoint the sandboxed worker queries balances from" className="has-tip">
                Worker RPC URL
              </span>
            </label>
            <div className="row">
              <input id="worker-rpc" placeholder="https://ethereum-rpc.publicnode.com" spellCheck={false} />
              <button id="copy" type="button" className="ghost" title="Copy the bootstrap URL here">
                Use same
              </button>
            </div>
          </div>
          <div className="field">
            <label htmlFor="specifier">
              <span title="The on-chain IWorkerSpecifier pinning the worker bundle by keccak256" className="has-tip">
                Specifier contract
              </span>
            </label>
            <input id="specifier" placeholder="0x…" spellCheck={false} />
          </div>
          <div className="field">
            <label htmlFor="config">
              <span title="Delivered to the worker as-is; the harness never interprets it" className="has-tip">
                Worker config (§7.1)
              </span>
            </label>
            <textarea id="config" rows={4} placeholder="{ }" spellCheck={false}></textarea>
            <p className="field-note">Arbitrary JSON, defined by the network. Leave it blank if the worker takes none.</p>
            <p className="field-note warn" id="config-note"></p>
          </div>
        </div>

        <div className="card">
          <h2>Watch</h2>
          <div className="field">
            <label htmlFor="watch">Address</label>
            <input id="watch" placeholder="0x…" spellCheck={false} />
          </div>
          <div className="field">
            <button id="toggle" className="primary" type="button">
              Start watching
            </button>
          </div>
          <div className="status">
            <span id="pill" className="pill">
              idle
            </span>
            <span id="detail" className="detail"></span>
          </div>
        </div>

        <div className="card" id="balance-card">
          <h2>Balance</h2>
          <div id="balance">
            – <span className="unit">ETH</span>
          </div>
          <div id="delta"></div>
          <div id="checked"></div>
        </div>

        {/* Deliberately explicit about the unpacked-install dance. Chrome cannot
            load a .zip directly and this extension is not in any store, so a
            download link with no instructions is a dead end for most readers. */}
        <div className="card">
          <h2>Run it as a browser extension</h2>
          <p className="field-note">
            The same demo, packaged for Chrome with{" "}
            <a href="https://github.com/0xbow-io/anon-rpc-rs/tree/main/impl/browser-extension-harness">
              <code>@0xbow-io/anon-rpc-rs-browser-extension-harness</code>
            </a>
            . A service worker owns the harness, an offscreen document holds the null-origin sandbox, and the worker
            stays verified and running between popup opens.
          </p>
          <p>
            <a className="btn" href={`${import.meta.env.BASE_URL}anon-rpc-demo-extension.zip`} download>
              {`Download extension (${size})`}
            </a>
          </p>
          <ol className="field-note install-steps">
            <li>Unzip it. Chrome loads a folder, not an archive.</li>
            <li>
              Open <code>chrome://extensions</code> and turn on <strong>Developer mode</strong>.
            </li>
            <li>
              Choose <strong>Load unpacked</strong> and pick the unzipped folder.
            </li>
            <li>
              Open the extension's popup and press <strong>Start watching</strong>.
            </li>
          </ol>
          <p className="field-note">
            Unsigned and not in the Chrome Web Store: it is a demo of the standard, not a product. The source is{" "}
            <a href="https://github.com/0xbow-io/anon-rpc-rs/tree/main/impl/demo-extension"><code>impl/demo-extension</code></a>.
          </p>
        </div>

        <p className="foot-note">
          Under the hood: the bootstrap RPC is used once to read <code>workerHash()</code> and{" "}
          <code>workerResolvers()</code> from the specifier contract; the worker bundle is fetched, its{" "}
          <code>keccak256</code> verified against the pinned hash, and only then executed, inside a Web Worker in a
          null-origin sandboxed iframe with no access to this page. Balance queries flow through the worker's{" "}
          <code>fetch</code>. Settings persist in your browser.
        </p>
      </main>

      {/* Drop target for an unpublished worker. Hidden until a drag arrives; the
          confirmation below is deliberately a separate step, because accepting a
          file here means running its code. */}
      <div className="drop-veil" id="drop-veil" hidden>
        <div className="drop-card">
          <div className="drop-title">Drop a worker bundle</div>
          <p>
            A single <code>.js</code> file. It runs in the sandbox, pinned to its own hash.
          </p>
        </div>
      </div>

      <div className="confirm-veil" id="confirm-veil" hidden>
        <div className="confirm-card" role="dialog" aria-modal="true" aria-labelledby="confirm-title">
          <h2 id="confirm-title">Run this worker?</h2>
          <dl className="confirm-facts">
            <dt>File</dt>
            <dd id="confirm-name"></dd>
            <dt>Size</dt>
            <dd id="confirm-size"></dd>
            <dt>keccak256</dt>
            <dd className="hash" id="confirm-hash"></dd>
          </dl>
          <p className="confirm-note">
            This file has not been published on-chain, so nothing vouches for it but you. It runs under the same §4
            rules as a published worker (this page pins the hash above, and the harness verifies the bytes against it)
            and inside the same sandbox, with no access to this page. It can still make network requests, and they will
            carry your IP.
          </p>
          <p className="confirm-note dim">Not saved: reload the page and it is gone.</p>
          <div className="confirm-actions">
            <button className="ghost" id="confirm-cancel" type="button">
              Cancel
            </button>
            <button className="primary" id="confirm-run" type="button">
              Run it
            </button>
          </div>
        </div>
      </div>

      {/* §13 log drawer. Collapsed by default, because the demo works without
          ever opening it; the collapsed bar still shows the latest line, which
          is how you notice there is something to open.

          Two sources share it: this page's own lifecycle events, and the
          worker's §13 log calls collected through worker.acceptLog(). The source
          tag on each row is the point — the "worker" lines were produced inside
          the sandbox. */}
      <div className="log-drawer" id="log-drawer">
        <div className="log-bar">
          <button className="log-toggle" id="log-toggle" aria-expanded="false" aria-controls="log">
            <span className="log-chevron" aria-hidden="true">
              ▾
            </span>
            <span className="log-bar-title">Log</span>
            <span className="log-latest" id="log-latest">
              idle: nothing has run yet
            </span>
            <span className="log-count" id="log-count">
              0
            </span>
          </button>
          <button className="ghost sm" id="log-clear" type="button">
            Clear
          </button>
        </div>
        <div className="log-body">
          <div id="log" className="console" role="log" aria-live="polite"></div>
        </div>
      </div>
    </div>
  );
}
