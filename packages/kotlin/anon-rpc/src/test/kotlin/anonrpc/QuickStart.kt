package anonrpc

import android.content.Context

/** The README quick start, compiled here so that it keeps compiling. */
suspend fun quickStart(context: Context) {
    // Bootstraps Tor in the background, with its directories under the app's.
    val worker = AnonRpcWorker.tor(TorConfig.default(context))

    // Optional: fetches made before readiness wait for it.
    // worker.ready()

    // A standard request, routed over Tor.
    val response = worker.fetch(
        AnonRpcRequest(
            url = "https://ethereum-rpc.publicnode.com",
            method = "POST",
            headers = listOf("content-type" to "application/json"),
            body = AnonRpcRequest.Body.Bytes(
                """{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}""".toByteArray(),
            ),
        ),
    )
    println("${response.status} ${response.body.bytes().decodeToString()}")

    worker.close() // fails anything still in flight with `closed`
}
