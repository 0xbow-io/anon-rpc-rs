@_spi(AnonRpcWire) import AnonRpc
import Foundation
import Testing

/// Workers created from their wire documents, as the React Native bridge
/// creates them.
@Suite struct WireCreateTests {
    @Test func aSpecifierDocumentWithChainIdZeroIsUnsupported() {
        #expect {
            try AnonRpcWorker(
                wire: SpecifierInit(address: WorkerHostTests.address, specifierChainId: 0),
                rpcProvider: WorkerHostTests.Mainnet())
        } throws: { code(of: $0) == .unsupported }
    }
}
