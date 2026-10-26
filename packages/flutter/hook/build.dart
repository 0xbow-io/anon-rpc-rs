// Bundles the anon-rpc C ABI (crates/anon-rpc-c-abi) for the target as the
// code asset the bindings load: the prebuilt library at
// native/<rust target>/ in a release's package, or else one built with
// cargo, which needs the Rust toolchain with the target installed, and
// cargo-ndk for Android.

import 'dart:io';

import 'package:code_assets/code_assets.dart';
import 'package:hooks/hooks.dart';

void main(List<String> args) async {
  await build(args, (input, output) async {
    if (!input.config.buildCodeAssets) return;
    final code = input.config.code;
    final (triple, file) = _target(code);
    final rustTarget = code.targetOS == OS.android ? _androidRustTarget(triple) : triple;
    void bundle(Uri library) => output.assets.code.add(
      CodeAsset(
        package: input.packageName,
        name: 'src/bindings.g.dart',
        linkMode: DynamicLoadingBundled(),
        file: library,
      ),
    );

    final prebuilt = input.packageRoot.resolve('native/$rustTarget/$file');
    if (File.fromUri(prebuilt).existsSync()) {
      bundle(prebuilt);
      output.dependencies.add(prebuilt);
      return;
    }

    final root = input.packageRoot.resolve('../../');

    // Building the shared library alone lets the release profile's LTO run,
    // which Cargo skips while the crate's rlib is built in the same step.
    const rustc = ['rustc', '--release', '--locked', '-p', 'anon-rpc-c-abi', '--crate-type', 'cdylib'];
    final command = code.targetOS == OS.android
        ? ['ndk', '--platform', '${code.android.targetNdkApi}', '-t', triple, ...rustc]
        : [...rustc, '--target', triple];
    final environment = switch (code.targetOS) {
      OS.android => {'ANDROID_NDK_HOME': _ndk(code.cCompiler!.compiler)},
      // Clang and bindgen find the SDK's headers through SDKROOT.
      OS.iOS => {
        'SDKROOT': await _sdk(code.iOS.targetSdk == IOSSdk.iPhoneSimulator ? 'iphonesimulator' : 'iphoneos'),
        'IPHONEOS_DEPLOYMENT_TARGET': '${code.iOS.targetVersion}.0',
      },
      OS.macOS => {'SDKROOT': await _sdk('macosx'), 'MACOSX_DEPLOYMENT_TARGET': '${code.macOS.targetVersion}.0'},
      _ => <String, String>{},
    };
    final result = await Process.run('cargo', command, workingDirectory: root.toFilePath(), environment: environment);
    if (result.exitCode != 0) {
      throw Exception('cargo ${command.join(' ')} failed:\n${result.stderr}');
    }

    bundle(root.resolve('target/$rustTarget/release/$file'));
    // Every file and directory of the workspace crates the library is built
    // from, so that a change to any of them rebuilds it: a directory
    // dependency covers only the names of its direct children.
    output.dependencies.addAll([
      root.resolve('Cargo.lock'),
      root.resolve('Cargo.toml'),
      for (final crate in ['anon-rpc', 'anon-rpc-c-abi', 'anon-rpc-catalog', 'anon-rpc-wire'])
        for (final entry in [
          Directory.fromUri(root.resolve('crates/$crate/')),
          ...Directory.fromUri(root.resolve('crates/$crate/')).listSync(recursive: true),
        ])
          if (entry is File || entry is Directory) entry.uri,
    ]);
  });
}

/// The cargo target (an Android ABI for cargo-ndk) and the library's file
/// name.
(String, String) _target(CodeConfig code) {
  final arch = code.targetArchitecture;
  switch (code.targetOS) {
    case OS.android:
      return (
        switch (arch) {
          Architecture.arm64 => 'arm64-v8a',
          Architecture.arm => 'armeabi-v7a',
          Architecture.x64 => 'x86_64',
          _ => throw UnsupportedError('Android $arch'),
        },
        'libanon_rpc_c_abi.so',
      );
    case OS.iOS:
      final simulator = code.iOS.targetSdk == IOSSdk.iPhoneSimulator;
      return (
        switch (arch) {
          Architecture.arm64 => simulator ? 'aarch64-apple-ios-sim' : 'aarch64-apple-ios',
          Architecture.x64 => 'x86_64-apple-ios',
          _ => throw UnsupportedError('iOS $arch'),
        },
        'libanon_rpc_c_abi.dylib',
      );
    case OS.macOS:
      return (
        switch (arch) {
          Architecture.arm64 => 'aarch64-apple-darwin',
          Architecture.x64 => 'x86_64-apple-darwin',
          _ => throw UnsupportedError('macOS $arch'),
        },
        'libanon_rpc_c_abi.dylib',
      );
    default:
      throw UnsupportedError('${code.targetOS}');
  }
}

String _androidRustTarget(String abi) => switch (abi) {
  'arm64-v8a' => 'aarch64-linux-android',
  'armeabi-v7a' => 'armv7-linux-androideabi',
  _ => 'x86_64-linux-android',
};

/// The path of the Apple SDK [sdk].
Future<String> _sdk(String sdk) async {
  final result = await Process.run('xcrun', ['--sdk', sdk, '--show-sdk-path']);
  if (result.exitCode != 0) throw Exception('xcrun --sdk $sdk failed:\n${result.stderr}');
  return (result.stdout as String).trim();
}

/// The NDK root of a compiler at `<ndk>/toolchains/llvm/prebuilt/<host>/bin/clang`.
String _ndk(Uri compiler) => compiler.resolve('../../../../../').toFilePath();
