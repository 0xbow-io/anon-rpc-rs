use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::relay;
use anon_rpc_tor::target::refusal;

const VECTORS: &str = include_str!("vectors/targets.txt");

#[test]
fn targets_are_refused_as_arti_refuses_them() {
    let mut checked = 0_usize;
    for line in VECTORS.lines().filter(|line| line.starts_with("target ")) {
        let mut fields = line.splitn(4, ' ').skip(1);
        let (Some(expected), Some(port), Some(host)) =
            (fields.next(), fields.next(), fields.next())
        else {
            panic!("a malformed vector: {line:?}");
        };
        let port: u16 = port.parse().unwrap();
        let ours = refusal(host, port).map_or("allowed", Kind::name);
        assert_eq!(ours, expected, "{host:?} port {port}");
        checked += 1;
    }
    assert!(checked > 1_000, "only {checked} vectors");
}

#[test]
fn begins_carry_the_addrport_arti_writes() {
    let mut checked = 0_usize;
    for line in VECTORS.lines().filter(|line| line.starts_with("begin ")) {
        let mut fields = line.splitn(3, ' ').skip(1);
        let (Some(addrport), Some(host)) = (fields.next(), fields.next()) else {
            panic!("a malformed vector: {line:?}");
        };
        let (_, port) = addrport.rsplit_once(':').unwrap();
        let ours = relay::begin_target(host, port.parse().unwrap(), 0);
        let mut arti = addrport.as_bytes().to_vec();
        arti.push(0);
        assert_eq!(ours, arti, "{host:?}");
        checked += 1;
    }
    assert!(checked > 1_000, "only {checked} vectors");
}
