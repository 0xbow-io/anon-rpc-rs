import 'dart:convert';

import 'wire.g.dart';

/// A request for [AnonRpcWorker.fetch].
class AnonRpcRequest {
  /// [body] is a `List<int>` or `String`, which a redirect can resend, or a
  /// `Stream<List<int>>`, which streams as the request reads it and which a
  /// redirect other than 303 cannot resend.
  AnonRpcRequest(
    this.url, {
    this.method = 'GET',
    this.headers = const [],
    Object? body,
    this.redirect = Redirect.follow,
    this.fields = const {},
  }) : body = switch (body) {
         null || List<int>() || Stream<List<int>>() => body,
         String() => utf8.encode(body),
         _ => throw ArgumentError.value(body, 'body', 'not a List<int>, String or Stream<List<int>>'),
       };

  final Uri url;
  final String method;
  final List<(String, String)> headers;

  /// Null, a `List<int>`, or a `Stream<List<int>>`.
  final Object? body;
  final Redirect redirect;

  /// Forwarded entries (SPEC §9.1), delivered to a worker bundle as members of
  /// its `requestInit`; each value is an `AnonRpcValue`. `anonOptions` (§9.3)
  /// holds the options the specification defines, such as `isolationKey`. A
  /// name §9.1 models (`method`, `headers`, `body`, `redirect`, `signal`)
  /// fails the request with `unsupported`.
  final Map<String, Object?> fields;
}

/// A response, returned once its headers arrive.
class AnonRpcResponse {
  AnonRpcResponse.internal({required this.status, required this.headers, required this.url, required this.body});

  final int status;

  /// The fields in the order they arrived; repeated fields stay separate.
  final List<(String, String)> headers;

  /// The final URL, after redirects.
  final Uri url;

  /// The body as it arrives. Listen once; cancelling the subscription
  /// cancels the transfer.
  final Stream<List<int>> body;
}
