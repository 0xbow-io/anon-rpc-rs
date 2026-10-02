// A worker that answers each call with the header fields it received, as a
// JSON body, and with the response header fields that its request's
// `x-respond` field names as JSON. Each lane runs header-cases.json through it.
(async () => {
  anonRpcWorker.signalReady();
  for (;;) {
    const call = await anonRpcWorker.acceptCall();
    if (call.kind !== "fetch") continue;
    const headers = (call.requestInit && call.requestInit.headers) || [];
    const respond = headers.find(([name]) => name === "x-respond");
    const received = headers.filter(([name]) => name !== "x-respond");
    call.respond({
      status: 200,
      headers: respond ? JSON.parse(respond[1]) : [],
      body: new TextEncoder().encode(JSON.stringify(received)),
    });
  }
})();
