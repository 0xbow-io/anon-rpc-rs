import 'error_code.g.dart';

/// A failure of an anon-rpc operation.
class AnonRpcException implements Exception {
  AnonRpcException(this.code, this.message, {this.workerCode});

  /// Why the operation failed. Branch on it; [message] is diagnostic only.
  final ErrorCode code;

  final String message;

  /// The code a worker gave its own failure, such as `unsupported-chain`.
  final String? workerCode;

  @override
  String toString() => 'AnonRpcException(${workerCode ?? code.code}): $message';
}
