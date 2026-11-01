package anonrpc

import anonrpc.generated.ErrorCode
import anonrpc.generated.Native
import java.util.concurrent.Executors
import kotlin.coroutines.cancellation.CancellationException
import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.NonCancellable
import kotlinx.coroutines.suspendCancellableCoroutine
import kotlinx.coroutines.withContext
import kotlin.coroutines.resumeWithException

/**
 * Throws the failure [status] reports, with the error JSON in [error]; by
 * the status alone when there is none, or it does not parse.
 */
internal fun checkStatus(status: Int, error: Array<ByteArray?> = arrayOfNulls(1)) {
    if (status == Native.STATUS_OK) return
    if (status == Native.STATUS_INVALID_HANDLE) {
        throw AnonRpcException(ErrorCode.INTERNAL_ERROR, "invalid anon-rpc handle")
    }
    val failure = error[0]?.let { json -> runCatching { Failure.fromWire(json) }.getOrNull() }
        ?: throw AnonRpcException(ErrorCode.fromStatus(status), "anon-rpc status $status")
    throw AnonRpcException(
        ErrorCode.fromCode(failure.code) ?: ErrorCode.INTERNAL_ERROR,
        failure.message,
        failure.workerCode,
        (failure.details as? AnonRpcValue.Map)?.entries?.toMap().orEmpty(),
    )
}

/** Threads for blocking native calls, so that none runs on a coroutine dispatcher. */
private val nativeThreads = Executors.newCachedThreadPool { task ->
    Thread(task, "anon-rpc").apply { isDaemon = true }
}

/** Runs [task] on a native thread. */
internal fun onNativeThread(task: () -> Unit) {
    nativeThreads.execute(task)
}

/**
 * Runs the blocking [call] on a native thread. Cancelling the coroutine
 * resumes it at once and runs [cancel], which makes [call] return; a value
 * [call] returns after that goes to [release].
 */
internal suspend fun <T> blocking(cancel: () -> Unit, release: (T) -> Unit = {}, call: () -> T): T =
    suspendCancellableCoroutine { continuation ->
        continuation.invokeOnCancellation { cancel() }
        nativeThreads.execute {
            runCatching(call).fold(
                onSuccess = { value -> continuation.resume(value) { _, unused, _ -> release(unused) } },
                onFailure = { error -> continuation.resumeWithException(error) },
            )
        }
    }

/** Blocks until [operation] finishes and returns its JSON result. */
internal fun waitFor(operation: Long): ByteArray {
    val json = arrayOfNulls<ByteArray>(1)
    checkStatus(Native.operationWait(operation, json), json)
    return json[0] ?: ByteArray(0)
}

/**
 * Runs the blocking [call] on a native thread and returns how it settled.
 * Cancelling the coroutine runs [cancel], which makes [call] return, and
 * waits for it: a value [call] produced anyway, such as a log entry the
 * library had already taken, is returned rather than lost.
 */
internal suspend fun <T> settled(cancel: () -> Unit, call: () -> T): T {
    val outcome = CompletableDeferred<Result<T>>()
    nativeThreads.execute { outcome.complete(runCatching(call)) }
    return try {
        outcome.await().getOrThrow()
    } catch (cancelled: CancellationException) {
        cancel()
        withContext(NonCancellable) { outcome.await() }.getOrElse { throw cancelled }
    }
}

/**
 * Starts an operation with [start], which stores its handle in the array it
 * is given, then waits for its JSON result off the coroutine dispatchers and
 * frees it. Cancelling the coroutine cancels the operation, and a result it
 * already had is still returned.
 */
internal suspend fun runOperation(start: (LongArray) -> Int): ByteArray {
    val out = LongArray(1)
    checkStatus(start(out))
    val operation = out[0]
    try {
        return settled(cancel = { Native.operationCancel(operation) }) { waitFor(operation) }
    } finally {
        Native.operationFree(operation)
    }
}
