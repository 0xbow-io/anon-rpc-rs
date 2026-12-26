# The AnonRpc Swift package as a CocoaPod, for apps that link it through
# CocoaPods, such as React Native apps. Build Artifacts/AnonRpcC.xcframework
# with build-xcframework.sh first.
Pod::Spec.new do |s|
  s.name = "AnonRpc"
  s.version = "0.5.0-beta.1"
  s.summary = "Anonymized HTTP for iOS over the anon-rpc native library."
  s.homepage = "https://0xbow-io.github.io/anon-rpc-rs/packages/swift/"
  s.license = "MIT"
  s.authors = "anon-rpc contributors"
  s.source = { :git => "https://github.com/0xbow-io/anon-rpc-rs.git" }
  s.platform = :ios, "15.0"
  s.swift_version = "6.0"
  s.source_files = "Sources/AnonRpc/**/*.swift"
  s.resource_bundles = { "AnonRpcPrivacy" => ["Sources/AnonRpc/PrivacyInfo.xcprivacy"] }
  s.vendored_frameworks = "Artifacts/AnonRpcC.xcframework"
end
