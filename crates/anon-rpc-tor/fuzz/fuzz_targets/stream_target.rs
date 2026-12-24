#![no_main]
#![expect(
    clippy::disallowed_types,
    reason = "libFuzzer passes the target no state, so the one Arti client it asks lives in a static"
)]

use std::sync::OnceLock;

use anon_rpc_tor::target::refusal;
use arti_client::config::TorClientConfigBuilder;
use arti_client::{BootstrapBehavior, ErrorKind, HasKind as _, TorClient};
use libfuzzer_sys::fuzz_target;
use tor_rtcompat::ToplevelBlockOn as _;
use tor_rtmock::MockRuntime;

fn client() -> &'static std::sync::Arc<TorClient<MockRuntime>> {
    static CLIENT: OnceLock<std::sync::Arc<TorClient<MockRuntime>>> = OnceLock::new();
    CLIENT.get_or_init(|| {
        let root = std::env::temp_dir().join(format!("stream-target-{}", std::process::id()));
        let mut builder =
            TorClientConfigBuilder::from_directories(root.join("state"), root.join("cache"));
        builder.storage().permissions().dangerously_trust_everyone();
        TorClient::with_runtime(MockRuntime::new())
            .config(builder.build().expect("an Arti config"))
            .bootstrap_behavior(BootstrapBehavior::Manual)
            .create_unbootstrapped()
            .expect("an unbootstrapped Arti client")
    })
}

fuzz_target!(|data: &[u8]| {
    let Some((&[high, low], host)) = data.split_first_chunk::<2>() else {
        return;
    };
    let Ok(host) = std::str::from_utf8(host) else {
        return;
    };
    let port = u16::from_be_bytes([high, low]);
    let client = client();
    let arti = match client
        .runtime()
        .clone()
        .block_on(client.connect((host, port)))
    {
        Ok(_) => panic!("an unbootstrapped client opened {host:?}"),
        Err(error) => error.kind(),
    };
    let ours = refusal(host, port).map(anon_rpc_tor::kind::Kind::name);
    let onion_name = host.len() > ".onion".len()
        && host.is_char_boundary(host.len() - ".onion".len())
        && host[host.len() - ".onion".len()..].eq_ignore_ascii_case(".onion");
    match arti {
        ErrorKind::BootstrapRequired => assert_eq!(ours, None, "{host:?} port {port}"),
        ErrorKind::FeatureDisabled if onion_name => assert_eq!(ours, None, "{host:?} port {port}"),
        kind => assert_eq!(
            ours,
            Some(format!("{kind:?}").as_str()),
            "{host:?} port {port}"
        ),
    }
});
