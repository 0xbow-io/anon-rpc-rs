// The generated codecs against the wire catalog's conformance cases, header
// fields through a worker against the shared header cases, and the URL
// provider against a local JSON-RPC server.

import 'dart:convert';
import 'dart:typed_data';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';
import 'package:anon_rpc_rs/src/bindings.g.dart';
import 'package:anon_rpc_rs/src/native.dart';
import 'package:anon_rpc_rs/src/wire.g.dart';
import 'package:flutter_test/flutter_test.dart';
import 'package:http/http.dart' as http;

import 'support.dart';

/// Whether two JSON trees are equal, comparing numbers by value and objects
/// without regard to field order.
bool same(Object? a, Object? b) => switch ((a, b)) {
  (num a, num b) => a == b,
  (List a, List b) => a.length == b.length && [for (var i = 0; i < a.length; i++) same(a[i], b[i])].every((x) => x),
  (Map a, Map b) => a.length == b.length && a.keys.every((key) => b.containsKey(key) && same(a[key], b[key])),
  _ => a == b,
};

List<(String, String)> pairs(Object? json) => [for (final pair in json as List) (pair[0] as String, pair[1] as String)];

void main() {
  test('a failure that does not parse is reported by its status', () {
    for (final json in [null, Uint8List(0), utf8.encode('{"code":')]) {
      expect(
        () => check(ANON_RPC_STATUS_TIMEOUT, json),
        throwsA(
          isA<AnonRpcException>()
              .having((error) => error.code, 'code', ErrorCode.timeout)
              .having((error) => error.message, 'message', 'anon-rpc status 4'),
        ),
      );
    }
  });

  test('the codecs pass the conformance cases', () {
    final types = (jsonDecode(utf8.decode(conformance())) as Map)['types'] as Map<String, Object?>;
    for (final MapEntry(key: name, value: cases) in types.entries) {
      for (final valid in (cases as Map)['valid'] as List) {
        final json = valid['json'];
        expect(same(roundTrip(name, json), json), isTrue, reason: '$name: ${valid['name']}');
      }
      for (final invalid in cases['invalid'] as List? ?? const []) {
        expect(
          () => roundTrip(name, invalid['json']),
          throwsA(isA<AnonRpcException>()),
          reason: '$name: ${invalid['name']}',
        );
      }
    }
  });

  test('header fields keep their order and repeats in both directions', () async {
    final cases = (jsonDecode(utf8.decode(fixture('header-cases.json'))) as Map)['cases'] as List;
    final worker = bundleWorker(fixture('header-echo-worker.js'));
    addTearDown(worker.close);
    for (final test in cases) {
      final name = test['name'] as String;
      final request = AnonRpcRequest(
        Uri.parse('https://echo.test/'),
        headers: [...pairs(test['request']), ('x-respond', jsonEncode(test['response']))],
      );
      final response = await worker.fetch(request);
      expect(response.headers, pairs(test['ordered']), reason: name);
      final body = jsonDecode(utf8.decode(await http.ByteStream(response.body).toBytes()));
      expect(pairs(body), pairs(test['received']), reason: name);
    }
  });

  test('the URL provider posts a JSON-RPC request', () async {
    Object? received;
    final server = await LocalServer.start((connection) async {
      received = jsonDecode(await connection.readBody(await connection.readHead()));
      const reply = '{"jsonrpc":"2.0","id":1,"result":"0xabc"}';
      connection.write('HTTP/1.1 200 OK\r\ncontent-length: ${reply.length}\r\n\r\n$reply');
    });
    addTearDown(server.close);
    expect(await RpcProvider.url(server.url()).request('eth_call', [1]), '0xabc');
    expect(received, containsPair('method', 'eth_call'));
    expect(received, containsPair('params', [1]));
  });

  test('a JSON-RPC error fails the URL provider', () async {
    final server = await LocalServer.start((connection) async {
      await connection.readBody(await connection.readHead());
      const reply = '{"jsonrpc":"2.0","id":1,"error":{"code":-32000,"message":"rate limited"}}';
      connection.write('HTTP/1.1 200 OK\r\ncontent-length: ${reply.length}\r\n\r\n$reply');
    });
    addTearDown(server.close);
    await expectLater(
      RpcProvider.url(server.url()).request('eth_call', const []),
      throwsA(isA<AnonRpcException>().having((error) => error.code, 'code', ErrorCode.networkError)),
    );
  });
}
