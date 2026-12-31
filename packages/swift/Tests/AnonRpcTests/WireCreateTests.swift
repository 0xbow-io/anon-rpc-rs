@_spi(AnonRpcWire) import AnonRpc
import Foundation
import Testing

/// Workers created from their wire documents, as the React Native bridge
/// creates them.
@Suite struct WireCreateTests {
    static let starts = [
        WorkerStart(specifier: SpecifierInit(address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27")),
        WorkerStart(bundle: WorkerSettings()),
    ]

    /// Whether `error` is the refusal of a bundle start, which names the
    /// starts this build runs.
    static func refusesBundles(_ error: any Error) -> Bool {
        guard let error = error as? AnonRpcError else { return false }
        return error.code == .unsupported && error.message.contains("start with tor, nym, nox or direct")
    }

    @Test(arguments: starts) func aReplacingWorkerRefusesABundleStart(start: WorkerStart) {
        #expect { try AnonRpcWorker.replacing(wire: ReplacingInit(start: start)) } throws: { Self.refusesBundles($0) }
    }

    @Test(arguments: starts) func aPoolRefusesABundleStart(start: WorkerStart) {
        #expect { try WorkerPool(wire: PoolInit(start: start, maxWorkers: 1)) } throws: { Self.refusesBundles($0) }
    }
}
