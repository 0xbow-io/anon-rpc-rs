// On Apple targets, the shared library's install name is relative to the
// loading binary's run paths, so an app that bundles it finds it in its own
// frameworks directory rather than at the path it was built at. The header
// keeps room for a bundler, such as Flutter's, to rewrite it to a longer one.
fn main() {
    if std::env::var("CARGO_CFG_TARGET_VENDOR").as_deref() == Ok("apple") {
        println!("cargo:rustc-link-arg-cdylib=-Wl,-install_name,@rpath/libanon_rpc_c_abi.dylib");
        println!("cargo:rustc-link-arg-cdylib=-Wl,-headerpad_max_install_names");
    }
}
