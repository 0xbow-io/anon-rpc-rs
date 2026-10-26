package anonrpc

import anonrpc.generated.Native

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

/**
 * A provider that answers in the wire's own JSON, for a host that relays
 * requests to another runtime, such as the React Native module: [respond]
 * returns `ProviderResponse` JSON, which the library validates. [request] is
 * never called on it.
 */
@AnonRpcWireApi
interface WireRpcProvider : RpcProvider {
    fun respond(method: String, params: String): String

    override fun request(method: String, params: String): String =
        throw AnonRpcException(anonrpc.generated.ErrorCode.UNSUPPORTED, "a wire provider answers through respond")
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

/**
 * Answer the worker's requests through [provider] until it no longer reads
 * through it, each on a thread of its own, so that a slow one holds up no
 * other. A late answer, after the worker closed, is dropped.
 */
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
        onNativeThread {
            Native.providerRespond(handle, request.id, answer(request, provider), arrayOfNulls(1))
        }
    }
}

/** `ProviderResponse` JSON answering [request] through [provider]. */
@OptIn(AnonRpcWireApi::class)
private fun answer(request: ProviderRequest, provider: RpcProvider): ByteArray {
    val params = Wire.render(request.params).decodeToString()
    if (provider is WireRpcProvider) return provider.respond(request.method, params).toByteArray()
    val response = try {
        ProviderResponse.Result(Wire.parse(provider.request(request.method, params).toByteArray(), "RPC result"))
    } catch (error: Exception) {
        ProviderResponse.Error(error.message ?: error.toString())
    }
    return response.toWire()
}
