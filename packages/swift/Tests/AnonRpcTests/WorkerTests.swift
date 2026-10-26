import AnonRpc
import Foundation
import Testing

/// Fresh Tor directories, never the user's own.
func temporaryConfig() -> TorConfig {
    let root = FileManager.default.temporaryDirectory
        .appendingPathComponent("anon-rpc-\(UUID().uuidString)")
    return TorConfig(
        stateDirectory: root.appendingPathComponent("state"),
        cacheDirectory: root.appendingPathComponent("cache")
    )
}

func code(of error: any Error) -> ErrorCode? {
    (error as? AnonRpcError)?.code
}

@Test func constructsAndClosesTwice() throws {
    let worker = try AnonRpcWorker.tor(config: temporaryConfig())
    worker.close()
    worker.close()
}

@Test func failsWithClosedAfterClose() async throws {
    let worker = try AnonRpcWorker.tor(config: temporaryConfig())
    worker.close()

    await #expect { try await worker.ready() } throws: { code(of: $0) == .closed }
    let request = URLRequest(url: URL(string: "https://example.com/")!)
    await #expect { try await worker.data(for: request) } throws: { code(of: $0) == .closed }
}

@Test func rejectsAnFtpURL() async throws {
    let worker = try AnonRpcWorker.tor(config: temporaryConfig())
    defer { worker.close() }

    let request = URLRequest(url: URL(string: "ftp://example.com/")!)
    await #expect { try await worker.data(for: request) } throws: {
        code(of: $0) == .unsupported
    }
}

@Test func errorCodesAreTheRustCodes() throws {
    // The codes `ErrorCode::as_str` spells, in variant order.
    let source = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .appendingPathComponent("../../../../crates/anon-rpc/src/error.rs")
    let text = try String(contentsOf: source, encoding: .utf8)
    let body = try #require(text.range(of: "pub fn as_str").map { text[$0.upperBound...] })
    let match = try #require(body.range(of: "\n        }\n"))
    let rust = body[..<match.lowerBound]
        .split(separator: "\n")
        .compactMap { line in line.split(separator: "\"").dropFirst().first.map(String.init) }

    #expect(ErrorCode.allCases.map(\.rawValue) == rust)
}

@Test func theReadmeQuickStartIsTheCompiledOne() throws {
    let package = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .appendingPathComponent("../..")
    let readme = try String(
        contentsOf: package.appendingPathComponent("README.md"), encoding: .utf8)
    let quickStart = try #require(readme.components(separatedBy: "## Quick start\n").dropFirst().first)
    let fence = try #require(quickStart.components(separatedBy: "```swift\n").dropFirst().first)
        .components(separatedBy: "```\n")[0]
    let lines = fence.split(separator: "\n", omittingEmptySubsequences: false).dropLast()
    #expect(lines.count <= 32)

    // QuickStart.swift holds the same statements, indented inside a function.
    let compiled = try String(
        contentsOf: package.appendingPathComponent("Tests/AnonRpcTests/QuickStart.swift"),
        encoding: .utf8
    )
    let body = try #require(compiled.components(separatedBy: "async throws {\n").dropFirst().first)
        .split(separator: "\n", omittingEmptySubsequences: false)
        .dropLast(2)
        .map { $0.hasPrefix("    ") ? String($0.dropFirst(4)) : String($0) }
    let statements = lines.drop { $0.hasPrefix("import ") || $0.isEmpty }.map(String.init)
    #expect(statements == body)
}

#if os(iOS)
@Test func theDefaultDirectoriesAreExcludedFromBackup() throws {
    let worker = try AnonRpcWorker(bundle: fixture("passthrough-worker.js"))
    defer { worker.close() }

    let root = try FileManager.default.url(
        for: .applicationSupportDirectory, in: .userDomainMask, appropriateFor: nil, create: false
    ).appendingPathComponent("anon-rpc", isDirectory: true)
    #expect(try root.resourceValues(forKeys: [.isExcludedFromBackupKey]).isExcludedFromBackup == true)
}
#endif
