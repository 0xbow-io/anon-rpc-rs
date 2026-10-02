// A worker that forwards each call with its own `fetch`, passing the request
// body and the response body through as streams, without buffering either.
(async () => {
  anonRpcWorker.signalReady();
  for (;;) {
    const call = await anonRpcWorker.acceptCall();
    if (call.kind !== "fetch") continue;
    const init = call.requestInit || {};
    call.respond(
      fetch(call.url, {
        method: init.method,
        headers: init.headers,
        body: init.body,
        redirect: init.redirect,
        signal: init.signal,
        duplex: "half",
      }).then((response) => ({
        status: response.status,
        headers: [...response.headers],
        body: response.body,
        url: response.url,
      })),
    );
  }
})();
