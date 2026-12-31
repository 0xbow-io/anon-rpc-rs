fn main() {
    if std::env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "macos") {
        println!("cargo::rustc-cdylib-link-arg=-undefined");
        println!("cargo::rustc-cdylib-link-arg=dynamic_lookup");
        println!("cargo::rustc-cdylib-link-arg=-Wl,-install_name,@rpath/libanon_rpc_node.dylib");
    }
}
