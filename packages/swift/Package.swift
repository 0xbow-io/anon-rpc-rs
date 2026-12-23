// swift-tools-version:6.0
import PackageDescription

let package = Package(
    name: "AnonRpc",
    platforms: [.iOS(.v15), .macOS(.v13)],
    products: [
        .library(name: "AnonRpc", targets: ["AnonRpc"])
    ],
    targets: [
        // The C ABI of crates/anon-rpc-c-abi, built by build-xcframework.sh.
        .binaryTarget(name: "AnonRpcC", path: "Artifacts/AnonRpcC.xcframework"),
        .target(
            name: "AnonRpc",
            dependencies: ["AnonRpcC"],
            resources: [.copy("PrivacyInfo.xcprivacy")]
        ),
        .testTarget(name: "AnonRpcTests", dependencies: ["AnonRpc"]),
    ]
)
