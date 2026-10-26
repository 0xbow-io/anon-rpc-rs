import 'dart:async';
import 'dart:ffi';

import 'package:ffi/ffi.dart';

import 'bindings.g.dart';
import 'error.dart';
import 'native.dart';
import 'wire.g.dart';

/// Frees the native handles of URL providers that are no longer referenced.
final _httpProviders = Finalizer<int>((handle) => anon_rpc_http_provider_free(handle));

/// Reads a worker's specifier contract: the `request` of an EIP-1193
/// provider, returning the decoded JSON-RPC `result`.
final class RpcProvider {
  const RpcProvider(this.request);

  /// A provider that posts JSON-RPC requests to [url] over the plain
  /// network, through the library's own HTTP client. A JSON-RPC error, an
  /// HTTP error status or an unreachable endpoint fails a request with
  /// `ErrorCode.networkError`.
  factory RpcProvider.url(Uri url) {
    requireMatchingLibrary();
    final out = calloc<Uint64>();
    final int handle;
    try {
      withBytes(renderWire(HttpProviderInit(url: url.toString()).toJson()), (pointer, length) {
        checked((error) => anon_rpc_http_provider_new(pointer, length, out, error));
      });
      handle = out.value;
    } finally {
      calloc.free(out);
    }
    final provider = RpcProvider((method, params) async {
      final call = renderWire(RpcCall(method: method, params: params).toJson());
      final result = await runOperation(
        (operation) => withBytes(call, (pointer, length) {
          final error = calloc<AnonRpcBuffer>();
          try {
            final status = anon_rpc_http_provider_request(handle, pointer, length, operation, error);
            check(status, take(error.ref));
            return status;
          } finally {
            calloc.free(error);
          }
        }),
      );
      return parseWire(result, 'RPC result');
    });
    _httpProviders.attach(provider, handle);
    return provider;
  }

  final Future<Object?> Function(String method, List<Object?> params) request;
}

/// Answers the worker's provider requests with [provider] until the worker
/// stops reading, each as it arrives, so that a slow one holds up no other.
Future<void> serve(RpcProvider provider, int handle) async {
  for (;;) {
    final ProviderRequest next;
    try {
      next = ProviderRequest.fromJson(
        parseWire(await runOperation((out) => anon_rpc_provider_next(handle, out)), 'provider request'),
      );
    } on AnonRpcException {
      return;
    }
    unawaited(_answer(provider, handle, next));
  }
}

Future<void> _answer(RpcProvider provider, int handle, ProviderRequest request) async {
  ProviderResponse response;
  try {
    final params = (request.params as List?)?.cast<Object?>() ?? const <Object?>[];
    response = ProviderResponseResult(await provider.request(request.method, params));
  } catch (error) {
    response = ProviderResponseError(error is AnonRpcException ? error.message : '$error');
  }
  // A late answer, after the worker closed, is dropped.
  withBytes(renderWire(response.toJson()), (pointer, length) {
    unchecked((error) => anon_rpc_provider_respond(handle, request.id, pointer, length, error));
  });
}
