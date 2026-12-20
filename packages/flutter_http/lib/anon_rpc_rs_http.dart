/// A `package:http` client over an anon_rpc_rs `AnonRpcWorker`: every
/// request it sends goes through the worker.
library;

export 'src/client.dart' show AnonRpcClientException, AnonRpcHttpClient;
