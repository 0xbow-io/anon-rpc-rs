import 'dart:io';

import 'package:flutter_test/flutter_test.dart';

import 'quick_start.dart' as quick_start;

void main() {
  test('the README quick start is quick_start.dart, which compiles', () {
    final readme = File('README.md').readAsStringSync();
    final quickStart = RegExp(r'## Quick start\n\n(?:.+\n\n)?```dart\n([\s\S]*?)```').firstMatch(readme)?.group(1);
    expect(quickStart, File('test/quick_start.dart').readAsStringSync());
    expect(quickStart!.trimRight().split('\n').length, lessThanOrEqualTo(32));
    expect(quick_start.blockNumber, isA<Function>());
  });
}
