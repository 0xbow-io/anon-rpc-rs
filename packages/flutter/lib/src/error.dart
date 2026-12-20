import 'error_code.g.dart';

/// A failure of an anon-rpc operation.
class AnonRpcException implements Exception {
  AnonRpcException(this.code, this.message, {this.workerCode, this.details = const {}});

  /// Why the operation failed. Branch on it; [message] is diagnostic only.
  final ErrorCode code;

  final String message;

  /// The code a worker gave its own failure, such as `unsupported-chain`.
  final String? workerCode;

  /// The failure's other properties (§8), such as `torKind`, the Tor
  /// client's kind for a failed Tor stream, which tells an exit that failed to open a
  /// stream from a destination that refused it.
  final Map<String, Object?> details;

  @override
  String toString() => 'AnonRpcException(${workerCode ?? code.code}): $message';
}
