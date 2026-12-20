use std::convert::Infallible;

use anon_rpc_tor::relay::RelayCommand;
use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use anon_rpc_tor_sim::client::{self, Fault, Plan, Warm};
use anon_rpc_tor_sim::onion::{Behavior as OnionBehavior, Service};
use anon_rpc_tor_sim::relay::Event;
use tor_bytes::{Reader, Writeable as _};
use tor_cell::relaycell::hs::intro_payload::{IntroduceHandshakePayload, OnionKey};
use tor_cell::relaycell::hs::{EstablishRendezvous, Introduce2};
use tor_cell::relaycell::msg::Body as _;
use tor_hscrypto::Subcredential;
use tor_hscrypto::pk::{HsIntroPtSessionIdKey, HsSvcNtorKeypair, HsSvcNtorSecretKey};
use tor_linkspec::LinkSpec;
use tor_llcrypto::pk::{curve25519, ed25519};
use tor_proto::client::circuit::handshake::hs_ntor::server_receive_intro;

const SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
const COOKIE_LEN: usize = 20;

struct ArtiRng(Drbg);

impl rand_core::TryRng for ArtiRng {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(u32::from_le_bytes(self.0.array()))
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(u64::from_le_bytes(self.0.array()))
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        self.0.fill(dst);
        Ok(())
    }
}

impl rand_core::TryCryptoRng for ArtiRng {}

fn honest_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::None,
        warm: Warm::Cold,
        refresh: false,
        onion: Some(OnionBehavior::Honest),
        ..client::plan(seed)
    }
}

struct Cell {
    relay: usize,
    command: u8,
    data: Vec<u8>,
}

fn onion_cells(events: &[Event]) -> Vec<Cell> {
    events
        .iter()
        .filter_map(|event| match event {
            Event::OnionCell {
                relay,
                command,
                data,
            } => Some(Cell {
                relay: *relay,
                command: *command,
                data: data.clone(),
            }),
            _ => None,
        })
        .collect()
}

fn established_cookie(cell: &Cell) -> [u8; COOKIE_LEN] {
    let mut reader = Reader::from_slice(&cell.data);
    let parsed = EstablishRendezvous::decode_from_reader(&mut reader)
        .expect("Arti decodes ESTABLISH_RENDEZVOUS");
    let mut encoded = Vec::new();
    parsed
        .encode_onto(&mut encoded)
        .expect("Arti re-encodes it");
    assert_eq!(
        encoded, cell.data,
        "ESTABLISH_RENDEZVOUS carries only the cookie"
    );
    encoded.try_into().expect("a cookie")
}

fn decrypt_introduce(seed: u64, service: &Service, cell: &Cell) -> Vec<u8> {
    let mut reader = Reader::from_slice(&cell.data);
    let intro =
        Introduce2::decode_from_reader(&mut reader).expect("Arti decodes INTRODUCE1's layout");
    let mut header = Vec::new();
    intro
        .header()
        .write_onto(&mut header)
        .expect("Arti re-encodes the header");
    assert_eq!(
        header,
        intro.encoded_header(),
        "seed {seed}: header round trip"
    );
    let index = service
        .intros
        .iter()
        .position(|keys| keys.relay == cell.relay)
        .expect("INTRODUCE1 goes to one of the service's introduction points");
    let keys = &service.intros[index];
    let secret = curve25519::StaticSecret::from(service.intro_secret(index));
    let keypair = HsSvcNtorKeypair::from_secret_key(HsSvcNtorSecretKey::from(secret));
    let auth: [u8; 32] = *keys.auth.public_key();
    let auth = HsIntroPtSessionIdKey::from(
        ed25519::PublicKey::from_bytes(&auth).expect("a valid auth key"),
    );
    let subcredential = Subcredential::from(service.subcredential);
    let mut rng = ArtiRng(Drbg::new(&[3; SEED_LEN]));
    let (_, _, plaintext) = server_receive_intro(
        &mut rng,
        &keypair,
        &auth,
        &[subcredential],
        intro.encoded_header(),
        intro.encrypted_body(),
    )
    .expect("Arti's service side completes the client's hs-ntor handshake");
    plaintext
}

fn check_payload(
    seed: u64,
    world: &client::World,
    cookie: [u8; COOKIE_LEN],
    rend: usize,
    plaintext: &[u8],
) {
    let mut reader = Reader::from_slice(plaintext);
    let payload: IntroduceHandshakePayload = reader
        .extract()
        .expect("Arti decodes the INTRODUCE1 plaintext");
    let padding = reader.take_rest();
    assert!(
        padding.iter().all(|&byte| byte == 0),
        "seed {seed}: padding is zero"
    );
    let mut encoded = Vec::new();
    payload
        .write_onto(&mut encoded)
        .expect("Arti re-encodes the plaintext");
    assert_eq!(
        encoded,
        plaintext[..encoded.len()],
        "seed {seed}: plaintext round trip"
    );
    assert_eq!(
        *payload.cookie().as_ref(),
        cookie,
        "seed {seed}: the cookie names the rendezvous"
    );
    let identity = &world.net.relays[rend].identity;
    let OnionKey::NtorOnionKey(onion) = payload.onion_key() else {
        panic!("seed {seed}: an ntor onion key");
    };
    assert_eq!(
        onion.as_bytes(),
        &identity.ntor_public,
        "seed {seed}: the rendezvous ntor key"
    );
    let specs: Vec<LinkSpec> = payload
        .link_specifiers()
        .iter()
        .map(|spec| spec.parse().expect("Arti decodes every link specifier"))
        .collect();
    let rsa = specs
        .iter()
        .any(|spec| matches!(spec, LinkSpec::RsaId(id) if id.as_bytes() == identity.rsa_id()));
    let ed = specs
        .iter()
        .any(|spec| matches!(spec, LinkSpec::Ed25519Id(id) if id.as_bytes() == identity.ed_id()));
    let or_port = specs
        .iter()
        .any(|spec| matches!(spec, LinkSpec::OrPort(..)));
    assert!(
        rsa && ed && or_port,
        "seed {seed}: the link specifiers name the rendezvous point"
    );
}

fn check_seed(seed: u64) -> [u8; 32] {
    let plan = honest_plan(seed);
    let outcome = client::run_plan(seed, plan.clone());
    let replay = client::run_plan(seed, plan.clone());
    assert_eq!(
        outcome.digest, replay.digest,
        "seed {seed}: the run replays"
    );
    let world = client::world(seed, &plan);
    let service = world.net.onion.as_ref().expect("an onion service");
    let cells = onion_cells(&outcome.observed.events);
    let establish = cells
        .iter()
        .position(|cell| cell.command == RelayCommand::EstablishRendezvous as u8)
        .expect("the client establishes a rendezvous point");
    let introduce = cells
        .iter()
        .position(|cell| cell.command == RelayCommand::Introduce1 as u8)
        .expect("the client introduces itself");
    assert!(
        establish < introduce,
        "seed {seed}: ESTABLISH_RENDEZVOUS precedes INTRODUCE1"
    );
    let cookie = established_cookie(&cells[establish]);
    let plaintext = decrypt_introduce(seed, service, &cells[introduce]);
    check_payload(seed, &world, cookie, cells[establish].relay, &plaintext);
    outcome.digest
}

#[test]
fn onion_cells_decode_in_arti() {
    for &seed in SEEDS {
        check_seed(seed);
    }
}
