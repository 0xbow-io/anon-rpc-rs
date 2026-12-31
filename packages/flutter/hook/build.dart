// Bundles the anon-rpc C ABI (crates/anon-rpc-c-abi) for the target as the
// code asset the bindings load: the prebuilt library at
// native/<rust target>/ in a release's package, or else one built with
// cargo, which needs the Rust toolchain with the target installed.

import 'dart:io';

import 'package:code_assets/code_assets.dart';
import 'package:hooks/hooks.dart';

void main(List<String> args) async {
  await build(args, (input, output) async {
    if (!input.config.buildCodeAssets) return;
    final code = input.config.code;
    final (rustTarget, file) = _target(code);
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
    // The standard library's panic messages name its sources, which a
    // toolchain with the rust-src component has under the builder's home
    // directory.
    final sysroot = await _output('rustc', ['--print', 'sysroot'], root);
    final remap = "target.'cfg(all())'.rustflags=['--remap-path-prefix=$sysroot=/rust']";
    final command = [...rustc, '--target', rustTarget, '--config', remap];
    final environment = switch (code.targetOS) {
      // The NDK's clang wrapper for the target at the app's minimum API
      // level links the library.
      OS.android => {
        'CARGO_TARGET_${rustTarget.toUpperCase().replaceAll('-', '_')}_LINKER': _ndkClang(
          code.cCompiler!.compiler,
          rustTarget,
          code.android.targetNdkApi,
        ),
      },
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

    final library = root.resolve('target/$rustTarget/release/$file');
    bundle(library);
    output.dependencies.addAll([root.resolve('Cargo.lock'), root.resolve('Cargo.toml'), ...await _sources(library)]);
  });
}

/// The cargo target and the library's file name.
(String, String) _target(CodeConfig code) {
  final arch = code.targetArchitecture;
  switch (code.targetOS) {
    case OS.android:
      return (
        switch (arch) {
          Architecture.arm64 => 'aarch64-linux-android',
          Architecture.arm => 'armv7-linux-androideabi',
          Architecture.x64 => 'x86_64-linux-android',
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

/// Every file that cargo built [library] from, and the manifest of each crate
/// that holds one, so that a change to any of them rebuilds it. Cargo lists
/// the files beside the library, in a makefile rule that escapes the spaces
/// in a path.
Future<Set<Uri>> _sources(Uri library) async {
  final rule = await File(library.toFilePath().replaceFirst(RegExp(r'\.\w+$'), '.d')).readAsString();
  final files = rule
      .substring(rule.indexOf(': ') + 2)
      .trim()
      .split(RegExp(r'(?<!\\) '))
      .map((path) => File(path.replaceAll(r'\ ', ' ')));
  return {
    for (final file in files) ...[file.uri, _manifest(file.parent)],
  };
}

/// The manifest of the crate that [directory] is in.
Uri _manifest(Directory directory) {
  final manifest = directory.uri.resolve('Cargo.toml');
  if (File.fromUri(manifest).existsSync()) return manifest;
  if (directory.parent.path == directory.path) throw Exception('no Cargo.toml above a source file');
  return _manifest(directory.parent);
}

/// The path of the Apple SDK [sdk].
Future<String> _sdk(String sdk) => _output('xcrun', ['--sdk', sdk, '--show-sdk-path']);

/// What [command] prints, run in [directory].
Future<String> _output(String command, List<String> arguments, [Uri? directory]) async {
  final result = await Process.run(command, arguments, workingDirectory: directory?.toFilePath());
  if (result.exitCode != 0) throw Exception('$command ${arguments.join(' ')} failed:\n${result.stderr}');
  return (result.stdout as String).trim();
}

/// The NDK's clang wrapper for [rustTarget] at API level [api], beside the
/// NDK's clang at [compiler]: `<clang target><api>-clang`, a `.cmd` script
/// on Windows.
String _ndkClang(Uri compiler, String rustTarget, int api) {
  final clangTarget = rustTarget == 'armv7-linux-androideabi' ? 'armv7a-linux-androideabi' : rustTarget;
  return compiler.resolve('$clangTarget$api-clang${Platform.isWindows ? '.cmd' : ''}').toFilePath();
}
