// The live checks of anon_rpc_rs and anon_rpc_rs_http on a device or
// simulator: native Tor through the package:http client, and mainnet over
// Tor, Nym and Nox through fetch.

import 'dart:convert';
import 'dart:io';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';
import 'package:anon_rpc_rs_http/anon_rpc_rs_http.dart';
import 'package:flutter_test/flutter_test.dart';
import 'package:integration_test/integration_test.dart';

final rpc = Uri.parse('https://ethereum-rpc.publicnode.com');

void main() {
  IntegrationTestWidgetsFlutterBinding.ensureInitialized();

  late AnonRpcWorker worker;

  setUpAll(() {
    final directory = Directory.systemTemp.createTempSync('anon-rpc-').path;
    worker = AnonRpcWorker.tor(stateDirectory: '$directory/state', cacheDirectory: '$directory/cache');
  });
  tearDownAll(() => worker.close());

  test('the Tor constructor answers IsTor', () async {
    await worker.ready;
    final response = await worker.client.get(Uri.parse('https://check.torproject.org/api/ip'));
    expect(response.statusCode, 200);
    expect(jsonDecode(response.body)['IsTor'], isTrue);
  }, timeout: const Timeout(Duration(minutes: 3)));

  Future<void> readsMainnetsChainId(AnonRpcWorker worker) async {
    final response = await worker.fetch(
      AnonRpcRequest(
        rpc,
        method: 'POST',
        headers: [('content-type', 'application/json')],
        body: '{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}',
      ),
    );
    expect(response.status, 200);
    expect(jsonDecode(await utf8.decodeStream(response.body))['result'], '0x1');
  }

  test(
    'a Tor worker reads mainnet\'s chain ID',
    () => readsMainnetsChainId(worker),
    timeout: const Timeout(Duration(minutes: 3)),
  );

  for (final (name, start) in [
    ('Nym', (String state, String cache) => AnonRpcWorker.nym(stateDirectory: state, cacheDirectory: cache)),
    ('Nox demo', (String state, String cache) => AnonRpcWorker.nox(stateDirectory: state, cacheDirectory: cache)),
  ]) {
    test('a $name worker reads mainnet\'s chain ID', () async {
      final directory = Directory.systemTemp.createTempSync('anon-rpc-').path;
      final worker = start('$directory/state', '$directory/cache');
      try {
        await worker.ready;
        await readsMainnetsChainId(worker);
      } finally {
        worker.close();
      }
    }, timeout: const Timeout(Duration(minutes: 3)));
  }
}
