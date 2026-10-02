package io.anonrpc

import kotlinx.coroutines.runBlocking
import org.json.JSONArray
import org.json.JSONObject
import org.junit.Assert.assertTrue
import org.junit.Assert.fail
import org.junit.Rule
import org.junit.Test
import org.junit.rules.TemporaryFolder

/**
 * The generated codecs against the wire catalog's conformance cases, and
 * header fields through a worker against the shared header cases. It runs
 * on the host JVM and on a device.
 */
class WireTest {
    @get:Rule
    val folder = TemporaryFolder()

    @Test
    fun theCodecsPassTheConformanceCases() {
        val types = JSONObject(fixture("wire.json").decodeToString()).getJSONObject("types")
        for (name in types.keys()) {
            val cases = types.getJSONObject(name)
            for (case in objects(cases.getJSONArray("valid"))) {
                val json = case.get("json")
                assertTrue("$name: ${case.getString("name")}", same(Wire.roundTrip(name, json), json))
            }
            for (case in objects(cases.optJSONArray("invalid") ?: JSONArray())) {
                try {
                    Wire.roundTrip(name, case.get("json"))
                    fail("$name: ${case.getString("name")} was accepted")
                } catch (_: AnonRpcException) {
                }
            }
        }
    }

    @Test
    fun headerFieldsKeepTheirOrderAndRepeatsInBothDirections() = runBlocking<Unit> {
        val cases = JSONObject(fixture("header-cases.json").decodeToString()).getJSONArray("cases")
        val worker = AnonRpcWorker(fixture("header-echo-worker.js"), folder.newFolder(), allowPrivateNetworks = true)
        for (case in objects(cases)) {
            val name = case.getString("name")
            val headers = Wire.pairs(case.get("request"), name) + ("x-respond" to case.get("response").toString())
            worker.fetch(AnonRpcRequest("https://echo.test/", headers = headers)).use { response ->
                assertTrue(name, same(Wire.pairs(response.headers), case.get("ordered")))
                val received = Wire.parse(response.body.bytes(), name)
                assertTrue(name, same(received, case.get("received")))
            }
        }
    }
}

private fun objects(array: JSONArray) = List(array.length()) { array.getJSONObject(it) }

/** Whether two JSON trees are equal, comparing numbers by value and objects without regard to field order. */
private fun same(a: Any?, b: Any?): Boolean = when {
    a is Number && b is Number -> a.toDouble() == b.toDouble()
    a is JSONArray && b is JSONArray -> a.length() == b.length() && (0 until a.length()).all { same(a.get(it), b.get(it)) }
    a is JSONObject && b is JSONObject ->
        a.length() == b.length() && a.keys().asSequence().all { b.has(it) && same(a.get(it), b.get(it)) }
    else -> a == b
}
