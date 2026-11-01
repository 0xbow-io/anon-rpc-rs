package anonrpc

import anonrpc.generated.ErrorCode
import anonrpc.generated.Native
import java.util.concurrent.ConcurrentHashMap
import okhttp3.Call
import okhttp3.EventListener
import okhttp3.Headers
import okhttp3.Interceptor
import okhttp3.MediaType
import okhttp3.MediaType.Companion.toMediaTypeOrNull
import okhttp3.OkHttpClient
import okhttp3.Protocol
import okhttp3.Request
import okhttp3.RequestBody
import okhttp3.Response
import okhttp3.ResponseBody
import okio.Buffer
import okio.BufferedSource
import okio.Sink
import okio.Source
import okio.Timeout
import okio.buffer

/**
 * An OkHttp client whose only interceptor sends each call through [worker],
 * so no OkHttp networking, redirect, retry, cookie or cache logic runs.
 * The library follows redirects unless a request's [Redirect] tag, set with
 * `Request.Builder.tag(Redirect::class.java, ...)`, says otherwise: an
 * interceptor cannot read the client's `followRedirects`.
 * `Call.cancel()` cancels the call's fetch, or its response body's transfer.
 */
internal fun workerClient(worker: AnonRpcWorker): OkHttpClient {
    val cancels = ConcurrentHashMap<Call, () -> Unit>()
    return OkHttpClient.Builder()
        .eventListener(object : EventListener() {
            override fun canceled(call: Call) {
                cancels[call]?.invoke()
            }
        })
        .addInterceptor { chain -> intercept(worker, chain, cancels) }
        .build()
}

private fun intercept(
    worker: AnonRpcWorker,
    chain: Interceptor.Chain,
    cancels: ConcurrentHashMap<Call, () -> Unit>,
): Response {
    val request = chain.request()
    val call = chain.call()
    val body = request.body
    val streamed = body != null && (body.isOneShot() || body.contentLength() < 0)
    val bytes = if (body != null && !streamed) Buffer().also(body::writeTo).readByteArray() else null
    val headers = request.headers.map { it.first to it.second }.toMutableList()
    val contentType = body?.contentType()
    if (contentType != null && request.header("content-type") == null) {
        headers += "content-type" to contentType.toString()
    }

    val started = worker.start(
        request.method,
        request.url.toString(),
        headers,
        request.tag(Redirect::class.java) ?: Redirect.FOLLOW,
        when {
            body == null -> Native.BODY_NONE
            streamed -> Native.BODY_STREAM
            else -> Native.BODY_BYTES
        },
        bytes,
    )
    cancels[call] = { Native.operationCancel(started.operation) }
    try {
        if (call.isCanceled()) Native.operationCancel(started.operation)
        if (streamed) upload(body!!, started.requestBody)
        val response = AnonRpcResponse.parse(waitFor(started.operation), worker)
        cancels[call] = { Native.bodyCancel(response.body.handle) }
        // A cancel that landed as the head arrived fails the call.
        if (call.isCanceled()) {
            response.close()
            throw AnonRpcException(ErrorCode.CANCELLED, "operation cancelled")
        }
        return response(request, response) { cancels.remove(call) }
    } catch (error: Throwable) {
        cancels.remove(call)
        throw error
    } finally {
        Native.operationFree(started.operation)
    }
}

/** Write [body] to the request body handle on a native thread, then free it. */
private fun upload(body: RequestBody, requestBody: Long) = onNativeThread {
    try {
        val sink = RequestBodySink(requestBody).buffer()
        body.writeTo(sink)
        sink.flush()
        Native.requestBodyFinish(requestBody)
    } catch (_: Exception) {
        // The call reports the failure: an unfinished body fails it.
    } finally {
        Native.requestBodyFree(requestBody)
    }
}

private class RequestBodySink(private val requestBody: Long) : Sink {
    override fun write(source: Buffer, byteCount: Long) {
        var left = byteCount
        while (left > 0) {
            val chunk = source.readByteArray(minOf(left, AnonRpcResponse.CHUNK.toLong()))
            writeRequestBody(requestBody, chunk, 0, chunk.size)
            left -= chunk.size
        }
    }

    override fun flush() {}

    override fun timeout(): Timeout = Timeout.NONE

    override fun close() {}
}

private fun response(request: Request, response: AnonRpcResponse, onClose: () -> Unit): Response {
    val headers = Headers.Builder()
    for ((name, value) in response.headers) headers.addUnsafeNonAscii(name, value)
    val built = headers.build()
    return Response.Builder()
        .request(request.newBuilder().url(response.url).build())
        .protocol(Protocol.HTTP_1_1)
        .code(response.status)
        .message("")
        .headers(built)
        .body(
            WorkerResponseBody(
                response.body,
                built["content-type"]?.toMediaTypeOrNull(),
                built["content-length"]?.toLongOrNull() ?: -1,
                onClose,
            ),
        )
        .build()
}

internal class WorkerResponseBody(
    internal val body: AnonRpcResponse.Body,
    private val contentType: MediaType?,
    private val contentLength: Long,
    private val onClose: () -> Unit,
) : ResponseBody() {
    private val source: BufferedSource = object : Source {
        override fun read(sink: Buffer, byteCount: Long): Long {
            val buffer = ByteArray(minOf(byteCount, AnonRpcResponse.CHUNK.toLong()).toInt())
            val count = body.read(buffer)
            if (count < 0) return -1
            sink.write(buffer, 0, count)
            return count.toLong()
        }

        override fun timeout(): Timeout = Timeout.NONE

        override fun close() {
            body.close()
            onClose()
        }
    }.buffer()

    override fun contentType(): MediaType? = contentType

    override fun contentLength(): Long = contentLength

    override fun source(): BufferedSource = source
}
