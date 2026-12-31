package anonrpc

import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import org.junit.Assert.assertEquals
import org.junit.Test
import org.junit.runner.RunWith

/** Where the library places an app's directories, on a device or emulator. */
@RunWith(AndroidJUnit4::class)
class DirectoriesTest {
    private val context = InstrumentationRegistry.getInstrumentation().targetContext

    @Test
    fun defaultTorConfigNamesOnlyTheAppRoots() {
        val expected = TorInit(dataRoot = context.noBackupFilesDir.path, cacheRoot = context.cacheDir.path)
        assertEquals(expected, TorConfig.default(context).init)
        assertEquals(WorkerStart(tor = expected), WorkerStart(tor = TorInit()).withAppRoots(context))
    }

    @Test
    fun defaultNymAndNoxConfigsNameOnlyTheAppRoots() {
        val nym = NymInit(dataRoot = context.noBackupFilesDir.path, cacheRoot = context.cacheDir.path)
        assertEquals(nym, NymConfig.default(context).init)
        assertEquals(WorkerStart(nym = nym), WorkerStart(nym = NymInit()).withAppRoots(context))
        val nox = NoxInit(dataRoot = context.noBackupFilesDir.path, cacheRoot = context.cacheDir.path)
        assertEquals(nox, NoxConfig.default(context).init)
        assertEquals(WorkerStart(nox = nox), WorkerStart(nox = NoxInit()).withAppRoots(context))
    }
}
