import 'dart:async';
import 'dart:convert';
import 'dart:io';
import 'dart:typed_data';

/// A fixture of the anon-rpc crate's worker host tests.
Uint8List fixture(String name) => File('../../crates/anon-rpc/src/tests/fixtures/$name').readAsBytesSync();

/// The wire catalog's conformance cases.
Uint8List conformance() => File('../../crates/anon-rpc-wire/conformance/wire.json').readAsBytesSync();

/// One accepted connection of a [LocalServer].
class Connection {
  Connection(this.socket) {
    socket.listen(
      (data) {
        _buffer.add(data);
        _wake();
      },
      onDone: () {
        _ended = true;
        _wake();
        if (!_closed.isCompleted) _closed.complete();
      },
      onError: (_) {},
      cancelOnError: false,
    );
  }

  final Socket socket;
  final _buffer = BytesBuilder();
  final _closed = Completer<void>();
  bool _ended = false;
  Completer<void>? _waiting;

  void _wake() {
    _waiting?.complete();
    _waiting = null;
  }

  /// Completes once the peer closes the connection.
  Future<void> get closed => _closed.future;

  String get _text => String.fromCharCodes(_buffer.toBytes());

  /// Waits until the bytes received so far contain [text]; false if the
  /// peer closed first.
  Future<bool> received(String text) async {
    while (!_text.contains(text)) {
      if (_ended) return false;
      await (_waiting = Completer()).future;
    }
    return true;
  }

  /// The request head, through its blank line.
  Future<String> readHead() async {
    await received('\r\n\r\n');
    final text = _text;
    final end = text.indexOf('\r\n\r\n') + 4;
    final rest = _buffer.takeBytes().sublist(end);
    _buffer.add(rest);
    return text.substring(0, end);
  }

  /// The request body that [head] announces with its `content-length`.
  Future<String> readBody(String head) async {
    final match = RegExp(r'content-length: (\d+)', caseSensitive: false).firstMatch(head);
    final length = int.parse(match?.group(1) ?? '0');
    while (_buffer.length < length && !_ended) {
      await (_waiting = Completer()).future;
    }
    return utf8.decode(_buffer.takeBytes());
  }

  void write(String text) => socket.add(text.codeUnits);

  void writeBytes(List<int> bytes) => socket.add(bytes);
}

/// A server on 127.0.0.1 that hands each connection to a handler, so a test
/// controls exactly when bytes reach the client.
class LocalServer {
  LocalServer._(this._server);

  static Future<LocalServer> start(FutureOr<void> Function(Connection) handle) async {
    final server = await ServerSocket.bind(InternetAddress.loopbackIPv4, 0);
    final local = LocalServer._(server);
    server.listen((socket) {
      local._sockets.add(socket);
      handle(Connection(socket));
    });
    return local;
  }

  final ServerSocket _server;
  final _sockets = <Socket>[];

  Uri url([String path = '/']) => Uri.parse('http://127.0.0.1:${_server.port}$path');

  Future<void> close() async {
    for (final socket in _sockets) {
      socket.destroy();
    }
    await _server.close();
  }
}

/// A fresh temporary directory, never the user's own.
String temporaryDirectory() => Directory.systemTemp.createTempSync('anon-rpc-').path;
