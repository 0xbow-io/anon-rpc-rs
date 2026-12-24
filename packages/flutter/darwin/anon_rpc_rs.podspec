# Carries the privacy manifest of the native library that hook/build.dart
# bundles. Flutter's code assets give a framework no place for one.
Pod::Spec.new do |s|
  s.name = "anon_rpc_rs"
  s.version = "0.4.0-beta.4"
  s.summary = "Privacy manifest of the anon-rpc native library."
  s.homepage = "https://0xbow-io.github.io/anon-rpc-rs/packages/flutter/"
  s.license = { :file => "../LICENSE" }
  s.authors = "anon-rpc contributors"
  s.source = { :path => "." }
  s.ios.deployment_target = "15.0"
  s.osx.deployment_target = "12.0"
  s.ios.dependency "Flutter"
  s.osx.dependency "FlutterMacOS"
  s.resource_bundles = { "anon_rpc_rs_privacy" => ["anon_rpc_rs/Sources/anon_rpc_rs/PrivacyInfo.xcprivacy"] }
end
