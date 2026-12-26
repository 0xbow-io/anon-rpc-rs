package anonrpc

import java.io.IOException
import java.net.InetAddress
import java.net.ServerSocket
import java.net.Socket
import java.util.concurrent.CountDownLatch
import java.util.concurrent.TimeUnit
import kotlin.concurrent.thread

/** A server on 127.0.0.1 that hands each connection to [handle] on a thread of its own. */
internal class LocalServer(handle: (Socket) -> Unit) : AutoCloseable {
    private val server = ServerSocket(0, 16, InetAddress.getByName("127.0.0.1"))

    init {
        thread(isDaemon = true) {
            while (true) {
                val socket = try {
                    server.accept()
                } catch (_: IOException) {
                    return@thread
                }
                thread(isDaemon = true) { socket.use(handle) }
            }
        }
    }

    fun url(path: String = "/") = "http://127.0.0.1:${server.localPort}$path"

    override fun close() = server.close()
}

internal fun Socket.readHead(): String {
    val head = StringBuilder()
    while (!head.endsWith("\r\n\r\n")) {
        val byte = getInputStream().read()
        if (byte < 0) break
        head.append(byte.toChar())
    }
    return head.toString()
}

internal fun Socket.write(text: String) {
    getOutputStream().write(text.toByteArray())
    getOutputStream().flush()
}

internal fun Socket.awaitClose() {
    val buffer = ByteArray(4096)
    try {
        while (getInputStream().read(buffer) >= 0) {
        }
    } catch (_: IOException) {
    }
}

internal fun CountDownLatch.fired() = await(10, TimeUnit.SECONDS)
