// anon_rpc_rs's live checks on a device or simulator: native Tor and the
// passthrough worker from its specifier on mainnet.

import 'dart:convert';
import 'dart:io';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';
import 'package:flutter_test/flutter_test.dart';
import 'package:integration_test/integration_test.dart';

final rpc = Uri.parse('https://ethereum-rpc.publicnode.com');

void main() {
  IntegrationTestWidgetsFlutterBinding.ensureInitialized();

  test('the Tor constructor answers IsTor', () async {
    final directory = Directory.systemTemp.createTempSync('anon-rpc-').path;
    final worker = AnonRpcWorker.tor(stateDirectory: '$directory/state', cacheDirectory: '$directory/cache');
    addTearDown(worker.close);
    await worker.ready;
    final response = await worker.client.get(Uri.parse('https://check.torproject.org/api/ip'));
    expect(response.statusCode, 200);
    expect(jsonDecode(response.body)['IsTor'], isTrue);
  }, timeout: const Timeout(Duration(minutes: 3)));

  test('the address constructor serves the passthrough worker', () async {
    final worker = AnonRpcWorker(
      address: '0x4fd77be300f31c5fe6ab266d35d27750a3478d27',
      rpcProvider: RpcProvider.url(rpc),
    );
    addTearDown(worker.close);
    await worker.ready;
    final response = await worker.client.post(
      rpc,
      headers: {'content-type': 'application/json'},
      body: '{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}',
    );
    expect(response.statusCode, 200);
    expect(jsonDecode(response.body)['result'], '0x1');
  });
}
