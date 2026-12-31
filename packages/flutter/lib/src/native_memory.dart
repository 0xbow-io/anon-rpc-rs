/// Memory from the C allocator for calls through `dart:ffi`.
library;

import 'dart:ffi';

// Leaf calls skip the switch out of Dart code, which costs more than a small
// allocation. None of these functions calls back or blocks.

@Native<Pointer<Void> Function(Size)>(symbol: 'malloc', isLeaf: true)
external Pointer<Void> _malloc(int size);

@Native<Pointer<Void> Function(Size, Size)>(symbol: 'calloc', isLeaf: true)
external Pointer<Void> _calloc(int count, int size);

@Native<Void Function(Pointer<Void>)>(symbol: 'free', isLeaf: true)
external void _free(Pointer<Void> block);

/// Blocks from `malloc(3)`, whose bytes start undefined.
const Allocator malloc = _CAllocator(zeroed: false);

/// Zeroed blocks from `calloc(3)`.
const Allocator calloc = _CAllocator(zeroed: true);

final class _CAllocator implements Allocator {
  const _CAllocator({required this.zeroed});

  final bool zeroed;

  /// A block of [byteCount] bytes, aligned for any C type, which the caller
  /// frees. Throws an [OutOfMemoryError] when the C allocator has none.
  @override
  Pointer<T> allocate<T extends NativeType>(int byteCount, {int? alignment}) {
    RangeError.checkNotNegative(byteCount, 'byteCount');
    // An allocator may answer a request for no bytes with a null pointer.
    final size = byteCount == 0 ? 1 : byteCount;
    final block = zeroed ? _calloc(size, 1) : _malloc(size);
    if (block == nullptr) throw const OutOfMemoryError();
    return block.cast();
  }

  @override
  void free(Pointer<NativeType> pointer) => _free(pointer.cast());
}
