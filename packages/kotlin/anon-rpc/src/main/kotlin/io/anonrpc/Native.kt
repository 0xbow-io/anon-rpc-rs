package io.anonrpc

import io.anonrpc.generated.ErrorCode
import io.anonrpc.generated.Native
import java.util.concurrent.Executors
import kotlinx.coroutines.suspendCancellableCoroutine
import kotlin.coroutines.resumeWithException

/** Throws the failure [status] reports, with the error JSON in [error]. */
internal fun checkStatus(status: Int, error: Array<ByteArray?> = arrayOfNulls(1)) {
    if (status == Native.STATUS_OK) return
    if (status == Native.STATUS_INVALID_HANDLE) {
        throw AnonRpcException(ErrorCode.INTERNAL_ERROR, "invalid anon-rpc handle")
    }
    val failure = error[0]?.let(Failure::fromWire)
        ?: throw AnonRpcException(ErrorCode.fromStatus(status), "anon-rpc status $status")
    throw AnonRpcException(
        ErrorCode.fromCode(failure.code) ?: ErrorCode.INTERNAL_ERROR,
        failure.message,
        failure.workerCode,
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
 * Starts an operation with [start], which stores its handle in the array it
 * is given, then waits for its JSON result off the coroutine dispatchers and
 * frees it. Cancelling the coroutine cancels the operation.
 */
internal suspend fun runOperation(start: (LongArray) -> Int): ByteArray {
    val out = LongArray(1)
    checkStatus(start(out))
    val operation = out[0]
    try {
        return blocking(cancel = { Native.operationCancel(operation) }) { waitFor(operation) }
    } finally {
        Native.operationFree(operation)
    }
}
