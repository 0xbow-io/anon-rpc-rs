import AnonRpc
import Foundation
import Testing

/// Checks against the live Tor, Nym and Nox networks and mainnet. Run with `ANON_RPC_LIVE=1`, or
/// `TEST_RUNNER_ANON_RPC_LIVE=1` under `xcodebuild test`.
@Suite(
    .enabled(if: ProcessInfo.processInfo.environment["ANON_RPC_LIVE"] == "1"), .serialized,
    .timeLimit(.minutes(5)))
struct LiveTests {
    static let worker = try! AnonRpcWorker.tor(config: temporaryConfig())
    static let check = URLRequest(url: URL(string: "https://check.torproject.org/api/ip")!)
    static let onion = URL(
        string: "http://2gzyxa5ihm7nsggfxnu52rck2vv4rvmdlkiu3zzui5du4xyclen53wid.onion/")!

    func isTor(_ data: Data) throws -> Bool {
        let object = try JSONSerialization.jsonObject(with: data) as? [String: Any]
        return object?["IsTor"] as? Bool == true
    }

    @Test func dataGoesOverTor() async throws {
        try await Self.worker.ready()
        let (data, response) = try await Self.worker.data(for: Self.check)
        #expect(response.statusCode == 200)
        #expect(response.url == Self.check.url)
        #expect(try isTor(data))
    }

    @Test func bytesGoOverTor() async throws {
        let (body, response) = try await Self.worker.bytes(for: Self.check)
        #expect(response.statusCode == 200)
        var data = Data()
        for try await chunk in body {
            data.append(chunk)
        }
        #expect(try isTor(data))
    }

    @Test func fetchesAnOnionService() async throws {
        let (_, response) = try await Self.worker.data(for: URLRequest(url: Self.onion))
        #expect(response.statusCode == 200)
    }

    @Test func taskCancellationCancelsAFetch() async throws {
        try await Self.worker.ready()
        let fetch = Task { try await Self.worker.data(for: Self.check) }
        try await Task.sleep(for: .milliseconds(20))
        fetch.cancel()
        await #expect { try await fetch.value } throws: { code(of: $0) == .cancelled }
    }

    /// Mainnet's chain ID, read over `worker`.
    func readsMainnetsChainId(over worker: AnonRpcWorker) async throws {
        var request = URLRequest(url: URL(string: "https://ethereum-rpc.publicnode.com")!)
        request.httpMethod = "POST"
        request.setValue("application/json", forHTTPHeaderField: "content-type")
        request.httpBody = Data(#"{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}"#.utf8)
        let (data, response) = try await worker.data(for: request)
        #expect(response.statusCode == 200)
        #expect(String(decoding: data, as: UTF8.self).contains(#""result":"0x1""#))
    }

    @Test func readsMainnetsChainIdOverTor() async throws {
        try await readsMainnetsChainId(over: Self.worker)
    }

    @Test func readsMainnetsChainIdOverNym() async throws {
        let dirs = temporaryConfig()
        let worker = try AnonRpcWorker.nym(
            config: NymConfig(stateDirectory: dirs.stateDirectory, cacheDirectory: dirs.cacheDirectory))
        try await worker.ready()
        try await readsMainnetsChainId(over: worker)
    }

    @Test func readsMainnetsChainIdOverTheNoxDemoNetwork() async throws {
        let dirs = temporaryConfig()
        let worker = try AnonRpcWorker.nox(
            config: NoxConfig(stateDirectory: dirs.stateDirectory, cacheDirectory: dirs.cacheDirectory))
        try await worker.ready()
        try await readsMainnetsChainId(over: worker)
    }
}
