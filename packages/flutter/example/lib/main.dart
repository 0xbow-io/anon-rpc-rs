import 'dart:convert';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';
import 'package:flutter/material.dart';

void main() => runApp(const MaterialApp(home: TorCheck()));

/// Fetches check.torproject.org over a native Tor worker and shows the
/// answer.
class TorCheck extends StatefulWidget {
  const TorCheck({super.key});

  @override
  State<TorCheck> createState() => _TorCheckState();
}

class _TorCheckState extends State<TorCheck> {
  final worker = AnonRpcWorker.tor();
  String result = 'Connecting to Tor…';

  @override
  void initState() {
    super.initState();
    worker
        .fetch(AnonRpcRequest(Uri.parse('https://check.torproject.org/api/ip')))
        .then((response) => utf8.decodeStream(response.body))
        .then(
          (body) => setState(() => result = 'IsTor: ${jsonDecode(body)['IsTor']}'),
          onError: (Object error) => setState(() => result = '$error'),
        );
  }

  @override
  void dispose() {
    worker.close();
    super.dispose();
  }

  @override
  Widget build(BuildContext context) => Scaffold(body: Center(child: Text(result)));
}
