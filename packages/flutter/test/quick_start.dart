import 'dart:convert';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';

Future<String> blockNumber() async {
  // Bootstraps Tor in the background.
  final worker = AnonRpcWorker.tor();

  // Optional: fetches made before readiness wait for it.
  // await worker.ready;

  // A standard request, routed over Tor.
  final response = await worker.fetch(
    AnonRpcRequest(
      Uri.parse('https://ethereum-rpc.publicnode.com'),
      method: 'POST',
      headers: [('content-type', 'application/json')],
      body: '{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}',
    ),
  );
  final body = await utf8.decodeStream(response.body);

  worker.close(); // fails anything still in flight with `closed`
  return jsonDecode(body)['result'] as String;
}
