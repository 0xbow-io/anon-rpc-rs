package io.anonrpc

import io.anonrpc.generated.Native

/**
 * Reads a worker's specifier contract: an EIP-1193-shaped JSON-RPC provider,
 * whose requests are not anonymized. It is called on a background thread
 * and may block.
 */
fun interface RpcProvider {
    /**
     * Send one request. [params] is the JSON array of its parameters; return
     * the JSON of its `result`. A thrown exception fails the read with
     * `network-error`.
     */
    fun request(method: String, params: String): String

    companion object {
        /**
         * A provider that posts JSON-RPC requests to [url] over the plain
         * network, through the library's own HTTP client. A JSON-RPC error, an
         * HTTP error status or an unreachable endpoint fails a request with
         * `network-error`.
         */
        @JvmStatic
        fun url(url: String): RpcProvider = UrlRpcProvider(url)
    }
}

private class UrlRpcProvider(url: String) : RpcProvider {
    private val handle: Long

    init {
        val out = LongArray(1)
        val error = arrayOfNulls<ByteArray>(1)
        checkStatus(Native.httpProviderNew(HttpProviderInit(url).toWire(), out, error), error)
        handle = out[0]
    }

    override fun request(method: String, params: String): String {
        val call = RpcCall(method, Wire.parse(params.toByteArray(), "RPC params")).toWire()
        val out = LongArray(1)
        val error = arrayOfNulls<ByteArray>(1)
        checkStatus(Native.httpProviderRequest(handle, call, out, error), error)
        try {
            return waitFor(out[0]).decodeToString()
        } finally {
            Native.operationFree(out[0])
        }
    }

    protected fun finalize() {
        Native.httpProviderFree(handle)
    }
}

/** Answer the worker's requests through [provider] until it no longer reads through it. */
internal fun serve(provider: RpcProvider, handle: Long) = onNativeThread {
    while (true) {
        val request = try {
            val out = LongArray(1)
            checkStatus(Native.providerNext(handle, out))
            try {
                ProviderRequest.fromWire(waitFor(out[0]))
            } finally {
                Native.operationFree(out[0])
            }
        } catch (_: AnonRpcException) {
            return@onNativeThread
        }
        val response = try {
            val result = provider.request(request.method, Wire.render(request.params).decodeToString())
            ProviderResponse.Result(Wire.parse(result.toByteArray(), "RPC result"))
        } catch (error: Exception) {
            ProviderResponse.Error(error.message ?: error.toString())
        }
        Native.providerRespond(handle, request.id, response.toWire(), arrayOfNulls(1))
    }
}
