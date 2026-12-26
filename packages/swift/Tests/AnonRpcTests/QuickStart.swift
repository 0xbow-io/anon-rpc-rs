import AnonRpc
import Foundation

/// The README quick start, compiled here so that it keeps compiling.
func quickStart() async throws {
    // Bootstraps Tor in the background.
    let worker = try AnonRpcWorker.tor()

    // Optional: fetches made before readiness wait for it.
    // try await worker.ready()

    // A standard URLRequest, routed over Tor.
    var request = URLRequest(url: URL(string: "https://ethereum-rpc.publicnode.com")!)
    request.httpMethod = "POST"
    request.setValue("application/json", forHTTPHeaderField: "content-type")
    request.httpBody = Data(
        #"{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}"#.utf8)

    let (data, response) = try await worker.data(for: request)
    print(response.statusCode, String(decoding: data, as: UTF8.self))

    worker.close()  // fails anything still in flight with `closed`
}
