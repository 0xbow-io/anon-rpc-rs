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
@Test func theDirectoriesWorkersUseAreExcludedFromBackup() throws {
    let root = try FileManager.default.url(
        for: .applicationSupportDirectory, in: .userDomainMask, appropriateFor: nil, create: false
    ).appendingPathComponent("anon-rpc", isDirectory: true)
    let caller = FileManager.default.temporaryDirectory
        .appendingPathComponent(UUID().uuidString, isDirectory: true)
    let workers = [
        try AnonRpcWorker(bundle: fixture("passthrough-worker.js")),
        try AnonRpcWorker(
            bundle: fixture("passthrough-worker.js"),
            storageDirectory: caller.appendingPathComponent("worker-storage")),
        try AnonRpcWorker.tor(),
        try AnonRpcWorker.tor(config: TorConfig(
            stateDirectory: caller.appendingPathComponent("tor-state"),
            cacheDirectory: caller.appendingPathComponent("tor-cache"))),
    ]
    defer { workers.forEach { $0.close() } }

    for base in [root, caller] {
        for name in ["worker-storage", "tor-state"] {
            let dir = base.appendingPathComponent(name, isDirectory: true)
            #expect(
                try dir.resourceValues(forKeys: [.isExcludedFromBackupKey]).isExcludedFromBackup == true,
                "\(dir.path)")
        }
    }
}

@Test func aDirectoryThatCannotBeExcludedFromBackupFailsTheWorker() throws {
    let dir = FileManager.default.temporaryDirectory
        .appendingPathComponent(UUID().uuidString, isDirectory: true)
    try FileManager.default.createDirectory(
        at: dir, withIntermediateDirectories: true, attributes: [.posixPermissions: 0o500])
    defer { try? FileManager.default.setAttributes([.posixPermissions: 0o700], ofItemAtPath: dir.path) }

    let error = #expect(throws: AnonRpcError.self) {
        try AnonRpcWorker(bundle: fixture("passthrough-worker.js"), storageDirectory: dir)
    }
    #expect(error?.code == .permissionDenied)
}
#endif
