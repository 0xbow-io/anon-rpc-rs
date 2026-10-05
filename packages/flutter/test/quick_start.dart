import 'dart:convert';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';

Future<String> blockNumber() async {
  final worker = AnonRpcWorker(
    // The anonymizing network's specifier contract, on mainnet.
    address: '0x4fd77be300f31c5fe6ab266d35d27750a3478d27',
    // Reads the specifier contract once; any JSON-RPC endpoint works.
    rpcProvider: RpcProvider.url(Uri.parse('https://ethereum-rpc.publicnode.com')),
  );

  // Optional: fetches made before readiness wait for it.
  // await worker.ready;

  // A package:http client, routed through the sandboxed worker.
  final response = await worker.client.post(
    Uri.parse('https://ethereum-rpc.publicnode.com'),
    headers: {'content-type': 'application/json'},
    body: '{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}',
  );

  worker.close(); // fails anything still in flight with `closed`
  return jsonDecode(response.body)['result'] as String;
}
