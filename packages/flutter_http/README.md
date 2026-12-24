# anon_rpc_rs_http for Flutter

A `package:http` client over an [`anon_rpc_rs`](../flutter/) worker, for code written against `http.Client`. Every request the client sends goes through the worker's `fetch`, over Tor for a `tor` worker. The package depends on `anon_rpc_rs` and `http`, and `anon_rpc_rs` depends on no HTTP library.

## Install

The package is an asset of this repository's GitHub releases, beside `anon_rpc_rs`. Download both and extract them into `vendor/`:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.4/anon-rpc-rs-flutter-0.4.0-beta.4.tar.gz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.4/anon-rpc-rs-flutter-http-0.4.0-beta.4.tar.gz
tar -xzf vendor/anon-rpc-rs-flutter-0.4.0-beta.4.tar.gz -C vendor
tar -xzf vendor/anon-rpc-rs-flutter-http-0.4.0-beta.4.tar.gz -C vendor
```

Then depend on both by path:

```yaml
dependencies:
  anon_rpc_rs:
    path: vendor/anon-rpc-rs-flutter-0.4.0-beta.4
  anon_rpc_rs_http:
    path: vendor/anon-rpc-rs-flutter-http-0.4.0-beta.4
```

In a checkout of this repository, depend on `packages/flutter` and `packages/flutter_http` as path dependencies.

## Use

With `package:anon_rpc_rs_http/anon_rpc_rs_http.dart` imported, `worker.client` is a `package:http` client over the worker. The following example asks the Tor Project's check service for the exit's address:

```dart
import 'package:anon_rpc_rs/anon_rpc_rs.dart';
import 'package:anon_rpc_rs_http/anon_rpc_rs_http.dart';

Future<String> torCheck() async {
  final worker = AnonRpcWorker.tor();
  final response = await worker.client.get(Uri.parse('https://check.torproject.org/api/ip'));
  worker.close();
  return response.body;
}
```

`worker.client` streams request bodies, honors the `abortTrigger` of an `AbortableRequest`, maps `followRedirects: false` to `Redirect.manual`, and wraps failures as `ClientException` (`RequestAbortedException` when `abortTrigger` completes). A failure the worker reports is an `AnonRpcClientException`, which carries the `code`, `workerCode`, and `details` of the `AnonRpcException`. Closing the client leaves the worker open.

## Tests

The following command runs the client against local servers through a direct worker:

```sh
cd packages/flutter_http && flutter test
```

The example app in `packages/flutter/example` runs a live check through the client.
