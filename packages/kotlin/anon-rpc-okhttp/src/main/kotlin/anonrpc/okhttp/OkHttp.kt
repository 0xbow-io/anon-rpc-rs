@file:JvmName("AnonRpcOkHttp")

package anonrpc.okhttp

import anonrpc.AnonRpcException
import anonrpc.AnonRpcRequest
import anonrpc.AnonRpcResponse
import anonrpc.AnonRpcWorker
import anonrpc.Redirect
import anonrpc.generated.ErrorCode
import java.util.concurrent.ConcurrentHashMap
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.channels.Channel
import kotlinx.coroutines.channels.SendChannel
import kotlinx.coroutines.channels.trySendBlocking
import kotlinx.coroutines.flow.Flow
import kotlinx.coroutines.flow.buffer
import kotlinx.coroutines.flow.channelFlow
import kotlinx.coroutines.launch
import kotlinx.coroutines.runBlocking
import okhttp3.Call
import okhttp3.EventListener
import okhttp3.Headers
import okhttp3.Interceptor
import okhttp3.MediaType.Companion.toMediaTypeOrNull
import okhttp3.OkHttpClient
import okhttp3.Protocol
import okhttp3.Request
import okhttp3.RequestBody
import okhttp3.Response
import okhttp3.ResponseBody.Companion.asResponseBody
import okio.Buffer
import okio.Sink
import okio.Source
import okio.Timeout
import okio.buffer

/** The most bytes of a streamed request body handed to the worker at once. */
private const val CHUNK = 64L * 1024

/**
 * An OkHttp client whose only interceptor sends each call through this
 * worker's [AnonRpcWorker.fetch], so no OkHttp networking, redirect, retry,
 * cookie or cache logic runs. Calls follow redirects unless a request's
 * [Redirect] tag, set with `Request.Builder.tag(Redirect::class.java, ...)`,
 * says otherwise: an interceptor cannot read the client's `followRedirects`.
 * `Call.cancel()` cancels the call's fetch, or its response body's transfer.
 * It reaches the worker through the client's event listener, so a client
 * derived with `newBuilder()` must keep that listener.
 */
fun AnonRpcWorker.okHttpClient(): OkHttpClient {
    val worker = this
    val calls = ConcurrentHashMap<Call, Job>()
    return OkHttpClient.Builder()
        .eventListener(object : EventListener() {
            override fun canceled(call: Call) {
                calls[call]?.cancel()
            }
        })
        .addInterceptor { chain -> intercept(worker, chain, calls) }
        .build()
}

/** The failure of a call that `Call.cancel()` cancelled, as the worker reports a cancelled fetch. */
private fun cancelled() = AnonRpcException(ErrorCode.CANCELLED, "operation cancelled")

private fun intercept(worker: AnonRpcWorker, chain: Interceptor.Chain, calls: ConcurrentHashMap<Call, Job>): Response {
    val request = chain.request()
    val call = chain.call()
    // The call's fetch, and then its body's transfer, run under this job, which `Call.cancel()` cancels.
    val job = Job()
    calls[call] = job
    try {
        if (call.isCanceled()) job.cancel()
        val response = try {
            runBlocking(job) { worker.fetch(anonRpcRequest(request), request.tag(Redirect::class.java) ?: Redirect.FOLLOW) }
        } catch (_: CancellationException) {
            throw cancelled()
        }
        // A cancel that landed as the head arrived fails the call.
        if (job.isCancelled) {
            response.close()
            throw cancelled()
        }
        return response(request, response, job) { calls.remove(call) }
    } catch (error: Throwable) {
        calls.remove(call)
        throw error
    }
}

private fun anonRpcRequest(request: Request): AnonRpcRequest {
    val body = request.body
    val headers = request.headers.map { it.first to it.second }.toMutableList()
    val contentType = body?.contentType()
    if (contentType != null && request.header("content-type") == null) {
        headers += "content-type" to contentType.toString()
    }
    return AnonRpcRequest(request.url.toString(), request.method, headers, body?.let(::requestBody))
}

/** A body of unknown length or marked one-shot streams; any other is sent as bytes, which a redirect can resend. */
private fun requestBody(body: RequestBody): AnonRpcRequest.Body =
    if (body.isOneShot() || body.contentLength() < 0) {
        AnonRpcRequest.Body.Stream(chunks(body))
    } else {
        AnonRpcRequest.Body.Bytes(Buffer().also(body::writeTo).readByteArray())
    }

/** The chunks [body] writes, each written once the worker has taken the one before. */
private fun chunks(body: RequestBody): Flow<ByteArray> = channelFlow {
    val chunks = this
    launch(Dispatchers.IO) {
        val sink = ChunkSink(chunks).buffer()
        body.writeTo(sink)
        sink.flush()
    }
}.buffer(Channel.RENDEZVOUS)

private class ChunkSink(private val chunks: SendChannel<ByteArray>) : Sink {
    override fun write(source: Buffer, byteCount: Long) {
        var left = byteCount
        // Bound: each pass takes at least one of the byteCount bytes the caller has in source.
        while (left > 0) {
            val chunk = source.readByteArray(minOf(left, CHUNK))
            chunks.trySendBlocking(chunk).getOrThrow()
            left -= chunk.size
        }
    }

    override fun flush() {}

    override fun timeout(): Timeout = Timeout.NONE

    override fun close() {}
}

private fun response(request: Request, response: AnonRpcResponse, job: Job, onClose: () -> Unit): Response {
    val headers = Headers.Builder()
    for ((name, value) in response.headers) headers.addUnsafeNonAscii(name, value)
    val built = headers.build()
    val body = BodySource(response.body, job, onClose).buffer().asResponseBody(
        built["content-type"]?.toMediaTypeOrNull(),
        built["content-length"]?.toLongOrNull() ?: -1,
    )
    return Response.Builder()
        .request(request.newBuilder().url(response.url).build())
        .protocol(Protocol.HTTP_1_1)
        .code(response.status)
        .message("")
        .headers(built)
        .body(body)
        .build()
}

/**
 * A response body read through its flow. The flow is collected under the
 * call's [job] once the first read asks for bytes, and hands each chunk to
 * the reader as it is taken; cancelling the job or closing the source ends
 * the transfer.
 */
private class BodySource(
    private val body: AnonRpcResponse.Body,
    private val job: Job,
    private val onClose: () -> Unit,
) : Source {
    private val chunks = Channel<ByteArray>()
    private var collecting = false
    private var chunk = ByteArray(0)
    private var offset = 0

    init {
        // A cancelled call ends the transfer even when nothing reads the body.
        job.invokeOnCompletion { body.close() }
    }

    override fun read(sink: Buffer, byteCount: Long): Long {
        if (offset == chunk.size) {
            chunk = next() ?: return -1
            offset = 0
        }
        val count = minOf(byteCount, (chunk.size - offset).toLong()).toInt()
        sink.write(chunk, offset, count)
        offset += count
        return count.toLong()
    }

    /** The next chunk, or null at the end of the body. */
    private fun next(): ByteArray? {
        if (!collecting) {
            collecting = true
            CoroutineScope(job + Dispatchers.Default)
                .launch { body.asFlow().collect { chunks.send(it) } }
                .invokeOnCompletion { cause -> chunks.close(cause) }
        }
        val result = runBlocking { chunks.receiveCatching() }
        result.getOrNull()?.let { return it }
        when (val cause = result.exceptionOrNull()) {
            null -> return null
            is CancellationException -> throw cancelled()
            else -> throw cause
        }
    }

    override fun timeout(): Timeout = Timeout.NONE

    override fun close() {
        job.cancel()
        body.close()
        onClose()
    }
}
