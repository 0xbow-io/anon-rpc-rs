// The package:http client over a direct worker through the C ABI, against
// local servers, without Tor.

import 'dart:async';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';
import 'package:anon_rpc_rs_http/anon_rpc_rs_http.dart';
import 'package:flutter_test/flutter_test.dart';
import 'package:http/http.dart' as http;

import '../../flutter/test/support.dart';

void main() {
  test('client routes requests through the worker', () async {
    final server = await LocalServer.start((connection) async {
      final head = await connection.readHead();
      final body = 'from the server: ${head.split(' ')[1]}';
      connection.write('HTTP/1.1 200 OK\r\ncontent-type: text/plain\r\ncontent-length: ${body.length}\r\n\r\n$body');
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(() {
      worker.close();
      return server.close();
    });
    final response = await worker.client.get(server.url('/path'));
    expect(response.body, 'from the server: /path');
    expect(response.headers['content-type'], 'text/plain');
  });

  test('client serves package:http through the worker', () async {
    final heads = <String>[];
    final server = await LocalServer.start((connection) async {
      final head = await connection.readHead();
      heads.add(head);
      if (head.startsWith('POST /echo')) {
        await connection.received('ping');
        connection.write(
          'HTTP/1.1 200 OK\r\nconnection: close\r\ncontent-length: 4\r\nx-reply: a\r\nx-reply: b\r\n\r\npong',
        );
      } else if (head.startsWith('GET /moved')) {
        connection.write('HTTP/1.1 302 Found\r\nconnection: close\r\nlocation: /echo\r\ncontent-length: 0\r\n\r\n');
      }
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(() {
      worker.close();
      return server.close();
    });
    final client = worker.client;

    final response = await client.post(server.url('/echo'), body: 'ping');
    expect(response.body, 'pong');
    expect(response.headers['x-reply'], 'a, b');
    expect(heads.single, startsWith('POST /echo'));

    final manual = http.Request('GET', server.url('/moved'))..followRedirects = false;
    final redirect = await client.send(manual);
    expect(redirect.statusCode, 302);
    expect(redirect.isRedirect, isTrue);

    final abort = Completer<void>();
    final held = http.AbortableRequest('GET', server.url('/held'), abortTrigger: abort.future);
    final sent = client.send(held);
    Timer(const Duration(milliseconds: 100), abort.complete);
    await expectLater(sent, throwsA(isA<http.RequestAbortedException>()));

    // A failure keeps its code, as an AnonRpcException does.
    await expectLater(
      client.get(Uri.parse('ftp://x.invalid/')),
      throwsA(isA<AnonRpcClientException>().having((e) => e.code, 'code', ErrorCode.unsupported)),
    );

    // Closing the client leaves the worker open.
    client.close();
    expect((await worker.client.post(server.url('/echo'), body: 'ping')).body, 'pong');
  });
}
