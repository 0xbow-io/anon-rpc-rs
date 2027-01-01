use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

use tcpip::{ip, udp};

use crate::exit::Manner;

pub const PORT: u16 = 53;
pub const ONLY_V6: &str = "v6.test";
pub const MISSING: &str = "missing.test";
pub const SILENT: &str = "silent.test";
const HEADER_LEN: usize = 12;
const STRANGER: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(9, 9, 9, 9)), 4_053);
const NOWHERE: Ipv4Addr = Ipv4Addr::new(203, 0, 113, 200);

pub struct Asked {
    from: SocketAddr,
    to: SocketAddr,
    message: Vec<u8>,
}

pub fn asked(packet: &[u8]) -> Option<Asked> {
    let packet = ip::parse(packet, true).ok()?;
    if packet.protocol != ip::PROTOCOL_UDP {
        return None;
    }
    let datagram = udp::parse(&packet).expect("a well-formed datagram");
    (datagram.destination_port == PORT).then(|| Asked {
        from: SocketAddr::new(packet.source, datagram.source_port),
        to: SocketAddr::new(packet.destination, PORT),
        message: datagram.payload.to_vec(),
    })
}

impl Asked {
    pub fn answers(&self, manner: Manner, before: u32, v4: Ipv4Addr, v6: Ipv6Addr) -> Vec<Vec<u8>> {
        let honest = self.packet(self.to, &self.answer(v4, v6));
        match manner {
            _ if self.question().0 == SILENT => Vec::new(),
            Manner::LosesFirstLookup if before == 0 => Vec::new(),
            Manner::LosesTwoLookups if before < 2 => Vec::new(),
            Manner::ForgesLookupFirst => {
                let mut forged = self.answer(NOWHERE, v6);
                forged[0] ^= 0x55;
                vec![self.packet(self.to, &forged), honest]
            }
            Manner::StrangerAnswersFirst => {
                let forged = self.answer(NOWHERE, v6);
                vec![self.packet(STRANGER, &forged), honest]
            }
            _ => vec![honest],
        }
    }

    fn question(&self) -> (String, u16, usize) {
        let mut labels = Vec::new();
        let mut at = HEADER_LEN;
        while self.message[at] != 0 {
            let end = at + 1 + usize::from(self.message[at]);
            labels.push(String::from_utf8(self.message[at + 1..end].to_vec()).expect("a name"));
            at = end;
        }
        let kind = u16::from_be_bytes([self.message[at + 1], self.message[at + 2]]);
        (labels.join("."), kind, at + 5)
    }

    fn answer(&self, v4: Ipv4Addr, v6: Ipv6Addr) -> Vec<u8> {
        let (host, kind, end) = self.question();
        let data = match (host.as_str(), kind) {
            (ONLY_V6, 28) => Some(v6.octets().to_vec()),
            (MISSING | ONLY_V6, _) | (_, 28) => None,
            _ => Some(v4.octets().to_vec()),
        };
        let code = if host == MISSING { 3 } else { 0 };
        let count = u8::from(data.is_some());
        let mut out = self.message[..2].to_vec();
        out.extend_from_slice(&[0x81, 0x80 | code, 0, 1, 0, count, 0, 0, 0, 0]);
        out.extend_from_slice(&self.message[HEADER_LEN..end]);
        if let Some(data) = data {
            out.extend_from_slice(&[0xc0, 0x0c]);
            out.extend_from_slice(&kind.to_be_bytes());
            out.extend_from_slice(&[0, 1, 0, 0, 1, 44, 0]);
            out.push(u8::try_from(data.len()).expect("an address"));
            out.extend_from_slice(&data);
        }
        out
    }

    fn packet(&self, source: SocketAddr, message: &[u8]) -> Vec<u8> {
        let mut out = vec![0u8; 1_500];
        let to = (self.from.ip(), self.from.port());
        let len = udp::write(&mut out, (source.ip(), source.port()), to, message);
        out.truncate(len.expect("a short answer"));
        out
    }
}
