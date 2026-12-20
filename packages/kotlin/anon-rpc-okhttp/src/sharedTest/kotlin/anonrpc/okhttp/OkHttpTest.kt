package anonrpc.okhttp

import anonrpc.AnonRpcException
import anonrpc.AnonRpcWorker
import anonrpc.LocalServer
import anonrpc.awaitClose
import anonrpc.fired
import anonrpc.generated.ErrorCode
import anonrpc.readHead
import anonrpc.write
import java.net.Socket
import java.util.concurrent.CountDownLatch
import kotlin.concurrent.thread
import okhttp3.Request
import okhttp3.RequestBody
import okio.BufferedSink
import org.junit.Assert.assertEquals
import org.junit.Assert.assertTrue
import org.junit.Assert.fail
import org.junit.Test

/**
 * The OkHttp client over a direct worker through the shipped C ABI, against
 * local servers. It runs on the host JVM and on a device.
 */
class OkHttpTest {
    private fun get(url: String) = Request.Builder().url(url).build()

    private fun chunkedFirst(socket: Socket) {
        socket.readHead()
        socket.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n")
    }

    @Test
    fun aCallStreamsItsResponseThroughTheWorker() {
        val rest = CountDownLatch(1)
        LocalServer { socket ->
            socket.readHead()
            socket.write("HTTP/1.1 201 Created\r\nx-a: 1\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n")
            rest.fired()
            socket.write("4\r\nrest\r\n0\r\n\r\n")
        }.use { server ->
            AnonRpcWorker.direct().okHttpClient().newCall(get(server.url())).execute().use { response ->
                assertEquals(201, response.code)
                assertEquals("1", response.header("x-a"))
                val source = response.body!!.source()
                assertEquals("first", source.readUtf8(5))
                rest.countDown()
                assertEquals("rest", source.readUtf8())
            }
        }
    }

    @Test
    fun aOneShotBodyStreamsBeforeItsWriterFinishes() {
        val arrived = CountDownLatch(1)
        LocalServer { socket ->
            socket.readHead()
            val received = StringBuilder()
            val buffer = ByteArray(4096)
            while (!received.endsWith("0\r\n\r\n")) {
                val count = socket.getInputStream().read(buffer)
                if (count < 0) return@LocalServer
                received.append(String(buffer, 0, count))
                if ("hello" in received) arrived.countDown()
            }
            socket.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
        }.use { server ->
            val body = object : RequestBody() {
                override fun contentType() = null

                override fun isOneShot() = true

                override fun writeTo(sink: BufferedSink) {
                    sink.writeUtf8("hello").flush()
                    // The server has the first bytes while the writer is still open.
                    assertTrue(arrived.fired())
                    sink.writeUtf8(" world")
                }
            }
            val request = Request.Builder().url(server.url()).post(body).build()
            AnonRpcWorker.direct().okHttpClient().newCall(request).execute().use { response ->
                assertEquals("ok", response.body!!.string())
            }
        }
    }

    @Test(timeout = 30_000)
    fun cancellingACallCancelsItsFetch() {
        val arrived = CountDownLatch(1)
        val closed = CountDownLatch(1)
        LocalServer { socket ->
            socket.readHead()
            arrived.countDown()
            socket.awaitClose()
            closed.countDown()
        }.use { server ->
            val call = AnonRpcWorker.direct().okHttpClient().newCall(get(server.url()))
            thread {
                if (arrived.fired()) call.cancel()
            }
            try {
                call.execute()
                fail("the call was not cancelled")
            } catch (error: AnonRpcException) {
                assertEquals(ErrorCode.CANCELLED, error.code)
            }
            assertTrue("the transfer ends", closed.fired())
        }
    }

    @Test(timeout = 30_000)
    fun cancellingACallEndsItsBodyTransfer() {
        val closed = CountDownLatch(1)
        LocalServer { socket ->
            chunkedFirst(socket)
            socket.awaitClose()
            closed.countDown()
        }.use { server ->
            val call = AnonRpcWorker.direct().okHttpClient().newCall(get(server.url()))
            val source = call.execute().body!!.source()
            assertEquals("first", source.readUtf8(5))
            call.cancel()
            try {
                source.readByte()
                fail("the read was not cancelled")
            } catch (error: AnonRpcException) {
                assertEquals(ErrorCode.CANCELLED, error.code)
            }
            assertTrue("the transfer ends", closed.fired())
        }
    }

    @Test
    fun closingAResponseEndsItsTransfer() {
        val closed = CountDownLatch(1)
        LocalServer { socket ->
            chunkedFirst(socket)
            socket.awaitClose()
            closed.countDown()
        }.use { server ->
            val response = AnonRpcWorker.direct().okHttpClient().newCall(get(server.url())).execute()
            assertEquals("first", response.body!!.source().readUtf8(5))
            response.close()
            assertTrue("the transfer ends", closed.fired())
        }
    }
}
