package anonrpc.okhttp

import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import anonrpc.AnonRpcException
import anonrpc.AnonRpcWorker
import anonrpc.TorConfig
import anonrpc.generated.ErrorCode
import java.io.File
import java.util.UUID
import kotlin.concurrent.thread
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

/** The OkHttp client against the live Tor network, on a device or emulator. */
@RunWith(AndroidJUnit4::class)
class LiveTest {
    companion object {
        private const val CHECK = "https://check.torproject.org/api/ip"
        private lateinit var worker: AnonRpcWorker

        @BeforeClass
        @JvmStatic
        fun start() {
            // Fresh Tor directories, never the app's own.
            val context = InstrumentationRegistry.getInstrumentation().targetContext
            val root = File(context.cacheDir, "anon-rpc-okhttp-test-${UUID.randomUUID()}")
            worker = AnonRpcWorker.tor(TorConfig(File(root, "state"), File(root, "cache")))
            runBlocking { withTimeout(300_000) { worker.ready() } }
        }

        @AfterClass
        @JvmStatic
        fun stop() {
            worker.close()
        }
    }

    @Test
    fun aCallGoesOverTor() {
        worker.okHttpClient().newCall(Request.Builder().url(CHECK).build()).execute().use { response ->
            assertEquals(200, response.code)
            assertTrue(JSONObject(response.body!!.string()).getBoolean("IsTor"))
        }
    }

    @Test
    fun callCancelCancelsTheFetch() {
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
}
