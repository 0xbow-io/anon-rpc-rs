import AnonRpc
import Foundation

/// The README quick start, compiled here so that it keeps compiling.
func quickStart() async throws {
    let worker = try AnonRpcWorker(
        // The anonymizing network's specifier contract, on mainnet.
        address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
        // Reads the specifier contract once; any JSON-RPC endpoint works.
        rpcProvider: .url(URL(string: "https://ethereum-rpc.publicnode.com")!)
    )

    // Optional: fetches made before readiness wait for it.
    // try await worker.ready()

    // A standard URLRequest, routed through the sandboxed worker.
    var request = URLRequest(url: URL(string: "https://rpc.example/")!)
    request.httpMethod = "POST"
    request.setValue("application/json", forHTTPHeaderField: "content-type")
    request.httpBody = Data(
        #"{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}"#.utf8)

    let (data, response) = try await worker.data(for: request)
    print(response.statusCode, String(decoding: data, as: UTF8.self))

    worker.close()  // fails anything still in flight with `closed`
}
