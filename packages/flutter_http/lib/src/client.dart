import 'package:anon_rpc_rs/anon_rpc_rs.dart';
import 'package:http/http.dart' as http;

/// A `package:http` client over the worker.
extension AnonRpcHttpClient on AnonRpcWorker {
  /// A `package:http` client that sends every request through this worker.
  /// Closing it leaves the worker open.
  http.Client get client => WorkerClient(this);
}

/// A `package:http` client over a worker. Request bodies stream to the
/// worker, `followRedirects` picks the worker's redirect mode, and an
/// [http.Abortable] request's `abortTrigger` cancels the fetch.
class WorkerClient extends http.BaseClient {
  WorkerClient(this._worker);

  final AnonRpcWorker _worker;

  @override
  Future<http.StreamedResponse> send(http.BaseRequest request) async {
    final abortTrigger = request is http.Abortable ? request.abortTrigger : null;
    final stream = request.finalize();
    try {
      final response = await _worker.fetch(
        AnonRpcRequest(
          request.url,
          method: request.method,
          headers: [for (final MapEntry(:key, :value) in request.headers.entries) (key, value)],
          // A buffered body can be resent on a redirect.
          body: request is http.Request
              ? (request.bodyBytes.isEmpty ? null : request.bodyBytes)
              : (request.contentLength == 0 ? null : stream),
          redirect: request.followRedirects ? Redirect.follow : Redirect.manual,
        ),
        abortTrigger: abortTrigger,
      );
      final fields = <String, String>{};
      for (final (name, value) in response.headers) {
        fields.update(name, (previous) => '$previous, $value', ifAbsent: () => value);
      }
      return http.StreamedResponse(
        response.body.handleError((Object error) => throw _clientException(error, request, abortTrigger != null)),
        response.status,
        headers: fields,
        request: request,
        isRedirect: response.status >= 300 && response.status < 400 && fields.containsKey('location'),
        contentLength: int.tryParse(fields['content-length'] ?? ''),
      );
    } catch (error) {
      throw _clientException(error, request, abortTrigger != null);
    }
  }

  static http.ClientException _clientException(Object error, http.BaseRequest request, bool abortable) {
    if (abortable && error is AnonRpcException && error.code == ErrorCode.cancelled) {
      return http.RequestAbortedException(request.url);
    }
    if (error is AnonRpcException) return AnonRpcClientException(error, request.url);
    return http.ClientException('$error', request.url);
  }

  /// Leaves the worker open.
  @override
  void close() {}
}

/// A request [WorkerClient] could not complete, with the code the library
/// or the worker failed it with, which a `package:http` caller can branch
/// on as an [AnonRpcException] caller does.
class AnonRpcClientException extends http.ClientException {
  AnonRpcClientException(AnonRpcException error, Uri? url)
    : code = error.code,
      workerCode = error.workerCode,
      details = error.details,
      super(error.message, url);

  /// Why the request failed.
  final ErrorCode code;

  /// The code a worker gave its own failure, such as `unsupported-chain`.
  final String? workerCode;

  /// The failure's other properties (§8), such as `torKind`.
  final Map<String, Object?> details;
}
