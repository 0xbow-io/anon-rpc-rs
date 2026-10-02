package io.anonrpc

import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import io.anonrpc.generated.ErrorCode
import io.anonrpc.generated.Native
import java.io.File
import java.util.UUID
import kotlin.concurrent.thread
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.async
import kotlinx.coroutines.delay
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.withTimeout
import okhttp3.Request
import org.json.JSONObject
import org.junit.AfterClass
import org.junit.Assert.assertEquals
import org.junit.Assert.assertTrue
import org.junit.Assert.fail
import org.junit.BeforeClass
import org.junit.Test
import org.junit.runner.RunWith

/** Checks against the live Tor network and mainnet, on a device or emulator. */
@RunWith(AndroidJUnit4::class)
class LiveTest {
    companion object {
        private const val CHECK = "https://check.torproject.org/api/ip"
        private const val EXIT_LIST = "https://check.torproject.org/torbulkexitlist"
        private lateinit var worker: AnonRpcWorker

        @BeforeClass
        @JvmStatic
        fun start() {
            // Fresh Tor directories, never the app's own.
            val context = InstrumentationRegistry.getInstrumentation().targetContext
            val root = File(context.cacheDir, "anon-rpc-test-${UUID.randomUUID()}")
            worker = AnonRpcWorker.tor(TorConfig(File(root, "state"), File(root, "cache")))
            runBlocking { withTimeout(300_000) { worker.ready() } }
        }

        @AfterClass
        @JvmStatic
        fun stop() {
            worker.close()
        }
    }

    private fun isTor(body: String) = JSONObject(body).getBoolean("IsTor")

    @Test
    fun fetchGoesOverTor() = runBlocking {
        val response = worker.fetch(AnonRpcRequest(CHECK))
        assertEquals(200, response.status)
        assertEquals(CHECK, response.url)
        assertTrue(isTor(response.body.bytes().decodeToString()))
    }

    @Test
    fun okHttpGoesOverTor() {
        worker.okHttpClient().newCall(Request.Builder().url(CHECK).build()).execute().use { response ->
            assertEquals(200, response.code)
            assertTrue(isTor(response.body!!.string()))
        }
    }

    @Test
    fun coroutineCancellationCancelsAFetch() = runBlocking {
        val fetch = async { worker.fetch(AnonRpcRequest(CHECK)) }
        delay(20)
        fetch.cancel()
        try {
            fetch.await()
            fail("the fetch was not cancelled")
        } catch (_: CancellationException) {
        }
    }

    @Test
    fun callCancelCancelsTheNativeOperation() {
        val call = worker.okHttpClient().newCall(Request.Builder().url(CHECK).build())
        thread {
            Thread.sleep(20)
            call.cancel()
        }
        try {
            call.execute()
            fail("the call was not cancelled")
        } catch (error: AnonRpcException) {
            assertEquals(ErrorCode.CANCELLED, error.code)
        }
    }

    @Test
    fun closingAResponseBodyFreesItsTransfer() {
        val response = worker.okHttpClient().newCall(Request.Builder().url(EXIT_LIST).build()).execute()
        val body = response.body as WorkerResponseBody
        body.source().readByte()
        response.close()

        // The native body is gone: its handle no longer names anything.
        val status = Native.bodyRead(body.body.handle, ByteArray(1), IntArray(1), arrayOfNulls(1))
        assertEquals(Native.STATUS_INVALID_HANDLE, status)
    }

    @Test
    fun theAddressConstructorServesThePassthroughWorker() = runBlocking {
        val context = InstrumentationRegistry.getInstrumentation().targetContext
        val rpc = "https://ethereum-rpc.publicnode.com"
        val passthrough = AnonRpcWorker(
            "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
            RpcProvider.url(rpc),
            File(context.cacheDir, "anon-rpc-test-${UUID.randomUUID()}"),
        )
        try {
            withTimeout(60_000) { passthrough.ready() }
            val response = passthrough.fetch(
                AnonRpcRequest(
                    rpc,
                    "POST",
                    listOf("content-type" to "application/json"),
                    AnonRpcRequest.Body.Bytes("""{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}""".toByteArray()),
                ),
            )
            assertEquals(200, response.status)
            assertTrue("\"result\":\"0x1\"" in response.body.bytes().decodeToString())
        } finally {
            passthrough.close()
        }
    }
}
