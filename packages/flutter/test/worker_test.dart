// Direct workers through the C ABI, against local servers: the package's
// fetch, bodies, logs, client and pools, without Tor.

import 'dart:async';
import 'dart:convert';
import 'dart:typed_data';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';
import 'package:flutter_test/flutter_test.dart';
import 'package:http/http.dart' as http;

import 'support.dart';

const address = '0x4fd77be300f31c5fe6ab266d35d27750a3478d27';

Matcher throwsCode(ErrorCode code) => throwsA(isA<AnonRpcException>().having((error) => error.code, 'code', code));

void main() {
  test('a direct worker serves a fetch', () async {
    final server = await LocalServer.start((connection) async {
      await connection.readHead();
      connection.write('HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok');
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(() {
      worker.close();
      return server.close();
    });
    await worker.ready;
    final response = await worker.fetch(AnonRpcRequest(server.url()));
    expect(response.status, 200);
    expect(utf8.decode(await http.ByteStream(response.body).toBytes()), 'ok');
  });

  test('a body arrives before the server ends it', () async {
    final rest = Completer<void>();
    final server = await LocalServer.start((connection) async {
      await connection.readHead();
      connection.write('HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n');
      await rest.future;
      connection.write('4\r\nrest\r\n0\r\n\r\n');
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(() {
      worker.close();
      return server.close();
    });
    final response = await worker.fetch(AnonRpcRequest(server.url()));
    final chunks = StreamIterator(response.body);
    expect(await chunks.moveNext().timeout(const Duration(seconds: 10)), isTrue);
    expect(utf8.decode(chunks.current), 'first');
    rest.complete();
    final tail = StringBuffer();
    while (await chunks.moveNext()) {
      tail.write(utf8.decode(chunks.current));
    }
    expect(tail.toString(), 'rest');
  });

  test('a body outlives the last reference to its worker', () async {
    final rest = Completer<void>();
    final server = await LocalServer.start((connection) async {
      await connection.readHead();
      connection.write('HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n');
      await rest.future;
      connection.write('4\r\nrest\r\n0\r\n\r\n');
    });
    addTearDown(server.close);
    final (chunks, worker) = await firstChunkFromUnreferencedWorker(server.url());
    expect(utf8.decode(chunks.current), 'first');
    // Allocate until the collector could reclaim the worker, then let its
    // finalizer run.
    Object? garbage;
    for (var i = 0; i < 200 && worker.target != null; i++) {
      garbage = List<int>.filled(1 << 20, i);
      await Future<void>.delayed(Duration.zero);
    }
    expect(garbage, isNotNull);
    await Future<void>.delayed(const Duration(milliseconds: 50));
    rest.complete();
    final tail = StringBuffer();
    while (await chunks.moveNext()) {
      tail.write(utf8.decode(chunks.current));
    }
    expect(tail.toString(), 'rest');
  });

  test('a streamed upload reaches the server before its producer finishes', () async {
    final arrived = Completer<void>();
    final server = await LocalServer.start((connection) async {
      await connection.readHead();
      if (await connection.received('hello')) arrived.complete();
      if (await connection.received('0\r\n\r\n')) {
        connection.write('HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok');
      }
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(() {
      worker.close();
      return server.close();
    });
    final producer = StreamController<List<int>>();
    producer.add(utf8.encode('hello'));
    final response = worker.fetch(AnonRpcRequest(server.url(), method: 'POST', body: producer.stream));
    // The server has the first bytes while the producer is still open.
    await arrived.future.timeout(const Duration(seconds: 10));
    await producer.close();
    final result = await response;
    expect(result.status, 200);
    expect(utf8.decode(await http.ByteStream(result.body).toBytes()), 'ok');
  });

  test('cancelling a blocked read ends the transfer', () async {
    final closed = Completer<void>();
    final server = await LocalServer.start((connection) async {
      await connection.readHead();
      connection.write('HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n');
      await connection.closed;
      closed.complete();
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(() {
      worker.close();
      return server.close();
    });
    final response = await worker.fetch(AnonRpcRequest(server.url()));
    final first = Completer<void>();
    final subscription = response.body.listen((_) => first.isCompleted ? null : first.complete());
    await first.future;
    // The next read blocks until the subscription is cancelled.
    await Future<void>.delayed(const Duration(milliseconds: 100));
    await subscription.cancel();
    await closed.future.timeout(const Duration(seconds: 10));
  });

  test('an abortTrigger aborts a fetch and its body', () async {
    final connections = <Future<void>>[];
    final server = await LocalServer.start((connection) async {
      connections.add(connection.closed);
      final head = await connection.readHead();
      if (head.startsWith('GET /body')) {
        connection.write('HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n');
      }
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(() {
      worker.close();
      return server.close();
    });

    // Before the headers arrive.
    final early = Completer<void>();
    final pending = worker.fetch(AnonRpcRequest(server.url('/head')), abortTrigger: early.future);
    Timer(const Duration(milliseconds: 100), early.complete);
    await expectLater(pending, throwsCode(ErrorCode.cancelled));
    await connections[0].timeout(const Duration(seconds: 10));

    // While the body streams.
    final late = Completer<void>();
    final response = await worker.fetch(AnonRpcRequest(server.url('/body')), abortTrigger: late.future);
    final chunks = StreamIterator(response.body);
    expect(await chunks.moveNext(), isTrue);
    final next = chunks.moveNext();
    late.complete();
    await expectLater(next, throwsCode(ErrorCode.cancelled));
    await connections[1].timeout(const Duration(seconds: 10));
  });

  test('close fails an unread body and ends its transfer', () async {
    final closed = Completer<void>();
    final server = await LocalServer.start((connection) async {
      await connection.readHead();
      connection.write('HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n');
      await connection.closed;
      closed.complete();
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(server.close);
    final response = await worker.fetch(AnonRpcRequest(server.url()));
    final chunks = StreamIterator(response.body);
    expect(await chunks.moveNext(), isTrue);
    worker.close();
    await expectLater(chunks.moveNext(), throwsCode(ErrorCode.closed));
    await closed.future.timeout(const Duration(seconds: 10));
    await expectLater(worker.fetch(AnonRpcRequest(server.url())), throwsCode(ErrorCode.closed));
  });

  test('a response reports its final URL after a redirect', () async {
    final server = await LocalServer.start((connection) async {
      final head = await connection.readHead();
      connection.write(
        head.startsWith('GET /start')
            ? 'HTTP/1.1 302 Found\r\nlocation: /final\r\ncontent-length: 0\r\n\r\n'
            : 'HTTP/1.1 200 OK\r\ncontent-length: 4\r\n\r\ndone',
      );
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(() {
      worker.close();
      return server.close();
    });
    final response = await worker.fetch(AnonRpcRequest(server.url('/start')));
    expect(utf8.decode(await http.ByteStream(response.body).toBytes()), 'done');
    expect(response.url, server.url('/final'));
  });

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

  test('a worker checks forwarded entries beside the request members', () async {
    final server = await LocalServer.start((connection) async {
      while (await connection.received('\r\n\r\n')) {
        await connection.readHead();
        connection.write('HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok');
      }
    });
    final worker = AnonRpcWorker.direct();
    addTearDown(() {
      worker.close();
      return server.close();
    });
    final response = await worker.fetch(
      AnonRpcRequest(
        server.url(),
        fields: {
          'anonOptions': {'isolationKey': 'account-1'},
          'bytes': Uint8List.fromList([1, 2]),
        },
      ),
    );
    expect(utf8.decode(await http.ByteStream(response.body).toBytes()), 'ok');
    // The crate reads `anonOptions.isolationKey` from the entries that crossed.
    await expectLater(
      worker.fetch(
        AnonRpcRequest(
          server.url(),
          fields: {
            'anonOptions': {'isolationKey': 7},
          },
        ),
      ),
      throwsCode(ErrorCode.unsupported),
    );
    await expectLater(
      worker.fetch(AnonRpcRequest(server.url(), fields: {'method': 'PUT'})),
      throwsCode(ErrorCode.unsupported),
    );
  });

  test('a retained log entry is read after close', () async {
    final worker = AnonRpcWorker.direct();
    await worker.ready;
    expect((await worker.acceptLog()).args, ['Tor is ready']);
    worker.close();
    expect((await worker.acceptLog()).args, ['worker closed']);
    await expectLater(worker.acceptLog(), throwsCode(ErrorCode.closed));
  });

  test('a malformed address is unsupported', () {
    expect(
      () => AnonRpcWorker(
        address: '0x1234',
        rpcProvider: RpcProvider((_, _) async => '0x1'),
        storageDirectory: temporaryDirectory(),
      ),
      throwsCode(ErrorCode.unsupported),
    );
  });

  test('a malformed expectedWorkerHash is unsupported', () {
    expect(
      () => AnonRpcWorker(
        address: address,
        rpcProvider: RpcProvider((_, _) async => '0x1'),
        expectedWorkerHash: '0x1234',
        storageDirectory: temporaryDirectory(),
      ),
      throwsCode(ErrorCode.unsupported),
    );
  });

  test('a specifierChainId of 0 or less is unsupported', () {
    for (final id in [0, -1]) {
      expect(
        () => AnonRpcWorker(
          address: address,
          rpcProvider: RpcProvider((_, _) async => '0x1'),
          specifierChainId: id,
          storageDirectory: temporaryDirectory(),
        ),
        throwsCode(ErrorCode.unsupported),
      );
    }
  });

  AnonRpcWorkerStart directStart() => AnonRpcWorkerStart.direct();

  /// A server that answers every request `ok`, one per connection.
  Future<LocalServer> okServer() => LocalServer.start((connection) async {
    await connection.readHead();
    connection.write('HTTP/1.1 200 OK\r\ncontent-length: 2\r\nconnection: close\r\n\r\nok');
  });

  Future<String> text(AnonRpcWorker worker, Uri url) async =>
      utf8.decode(await http.ByteStream((await worker.fetch(AnonRpcRequest(url))).body).toBytes());

  test('a replacing worker answers after a failed call', () async {
    final server = await okServer();
    final worker = AnonRpcWorker.replacing(directStart(), callTimeout: const Duration(seconds: 5));
    addTearDown(() {
      worker.close();
      return server.close();
    });
    // Nothing listens on port 1, so the first call fails; the crate's tests cover replacement.
    await expectLater(text(worker, Uri.parse('http://127.0.0.1:1/')), throwsA(isA<AnonRpcException>()));
    expect(await text(worker, server.url()), 'ok');
    await expectLater(worker.acceptLog(), throwsCode(ErrorCode.unsupported));
  });

  test('a pool gives each key one group and closes them all', () async {
    final server = await okServer();
    addTearDown(server.close);
    final pool = WorkerPool(directStart(), maxWorkers: 1);
    expect(await text(pool.group('a'), server.url()), 'ok');
    // Another worker for the key serves the same group; with a budget of
    // one, another group's worker would wait.
    final again = pool.group('a', idleClose: const Duration(minutes: 1));
    expect(await text(again, server.url()), 'ok');
    pool.close();
    await expectLater(text(again, server.url()), throwsCode(ErrorCode.closed));
    expect(() => pool.group('b'), throwsCode(ErrorCode.closed));
  });

  test("a group's ready asks the pool again on each read", () async {
    final pool = WorkerPool(directStart(), maxWorkers: 1);
    addTearDown(pool.close);
    final group = pool.group('a');
    await group.ready;
    group.close();
    await expectLater(group.ready, throwsCode(ErrorCode.closed));
  });

  test('a pool refuses a budget it cannot keep when it is constructed', () {
    for (final pool in <WorkerPool Function()>[
      () => WorkerPool(directStart(), maxWorkers: 0),
      () => WorkerPool(directStart(), maxWorkers: 1, spare: 2),
      () => WorkerPool(directStart(), maxWorkers: 1, idleClose: const Duration(seconds: -1)),
      () => WorkerPool(directStart(), maxWorkers: 1, idleClose: const Duration(microseconds: -1)),
    ]) {
      expect(pool, throwsCode(ErrorCode.unsupported));
    }
  });

  test('a replacing worker and a pool refuse a malformed start when they are constructed', () {
    final start = AnonRpcWorkerStart.specifier(address: '0x1234', rpcProvider: RpcProvider((_, _) async => '0x1'));
    expect(() => AnonRpcWorker.replacing(start), throwsCode(ErrorCode.unsupported));
    expect(() => WorkerPool(start, maxWorkers: 1), throwsCode(ErrorCode.unsupported));
    expect(
      () => AnonRpcWorker.replacing(directStart(), callTimeout: const Duration(milliseconds: -1)),
      throwsCode(ErrorCode.unsupported),
    );
  });
}

/// An iterator over a response body, past its first chunk, from a worker the
/// caller holds no reference to; neither the response nor its stream is
/// kept. The weak reference shows when the worker is collected.
Future<(StreamIterator<List<int>>, WeakReference<AnonRpcWorker>)> firstChunkFromUnreferencedWorker(Uri url) async {
  final worker = AnonRpcWorker.direct();
  final chunks = StreamIterator((await worker.fetch(AnonRpcRequest(url))).body);
  expect(await chunks.moveNext().timeout(const Duration(seconds: 10)), isTrue);
  return (chunks, WeakReference(worker));
}
