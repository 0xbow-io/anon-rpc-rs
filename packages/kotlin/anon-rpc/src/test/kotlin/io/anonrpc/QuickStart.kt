package io.anonrpc

import android.content.Context

/** The README quick start, compiled here so that it keeps compiling. */
suspend fun quickStart(context: Context) {
    val worker = AnonRpcWorker(
        context,
        // The anonymizing network's specifier contract, on mainnet.
        address = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
        // Reads the specifier contract once; any JSON-RPC endpoint works.
        rpcProvider = RpcProvider.url("https://ethereum-rpc.publicnode.com"),
    )

    // Optional: fetches made before readiness wait for it.
    // worker.ready()

    // A standard request, routed through the sandboxed worker.
    val response = worker.fetch(
        AnonRpcRequest(
            url = "https://rpc.example/",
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
