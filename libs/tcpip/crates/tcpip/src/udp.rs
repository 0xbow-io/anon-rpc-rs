use alloc::collections::VecDeque;
use alloc::vec::Vec;
use core::net::{IpAddr, SocketAddr};

use crate::checksum;
use crate::ip::{self, PROTOCOL_UDP, Packet, Refused};

pub const UDP_HEADER_BYTES: usize = 8;

#[derive(Debug, Clone, Copy)]
pub struct Datagram<'a> {
    pub source_port: u16,
    pub destination_port: u16,
    pub payload: &'a [u8],
}

pub fn parse<'a>(packet: &Packet<'a>) -> Result<Datagram<'a>, Refused> {
    let bytes = packet.payload;
    let word = |at: usize| -> Result<u16, Refused> {
        Ok(u16::from_be_bytes([
            *bytes.get(at).ok_or(Refused::Truncated)?,
            *bytes.get(at + 1).ok_or(Refused::Truncated)?,
        ]))
    };
    let length = usize::from(word(4)?);
    if length < UDP_HEADER_BYTES || length > bytes.len() {
        return Err(Refused::Malformed);
    }
    let datagram = bytes.get(..length).ok_or(Refused::Truncated)?;
    let stored = word(6)?;
    let required = packet.source.is_ipv6();
    if (stored != 0 || required) && !sim_canary!("udp-checksum-ignored") {
        let initial = ip::pseudo_sum(packet.source, packet.destination, PROTOCOL_UDP, length);
        if !checksum::verifies(checksum::sum(datagram, initial)) {
            return Err(Refused::Checksum);
        }
    }
    Ok(Datagram {
        source_port: word(0)?,
        destination_port: word(2)?,
        payload: datagram.get(UDP_HEADER_BYTES..).ok_or(Refused::Truncated)?,
    })
}

pub fn write(
    into: &mut [u8],
    source: (IpAddr, u16),
    destination: (IpAddr, u16),
    payload: &[u8],
) -> Option<usize> {
    let length = UDP_HEADER_BYTES + payload.len();
    let header_bytes = ip::write_header(into, source.0, destination.0, PROTOCOL_UDP, length)?;
    let datagram = into.get_mut(header_bytes..header_bytes + length)?;
    let [sp_high, sp_low] = source.1.to_be_bytes();
    let [dp_high, dp_low] = destination.1.to_be_bytes();
    let [len_high, len_low] = u16::try_from(length).ok()?.to_be_bytes();
    datagram
        .get_mut(..UDP_HEADER_BYTES)?
        .copy_from_slice(&[sp_high, sp_low, dp_high, dp_low, len_high, len_low, 0, 0]);
    datagram
        .get_mut(UDP_HEADER_BYTES..)?
        .copy_from_slice(payload);
    let initial = ip::pseudo_sum(source.0, destination.0, PROTOCOL_UDP, length);
    let mut sum = checksum::finish(checksum::sum(datagram, initial));
    if sum == 0 {
        sum = 0xffff;
    }
    let [high, low] = sum.to_be_bytes();
    *datagram.get_mut(6)? = high;
    *datagram.get_mut(7)? = low;
    Some(header_bytes + length)
}

pub const UDP_SOCKETS_MAX: usize = 4;
pub const UDP_QUEUE_DATAGRAMS_MAX: usize = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct UdpId {
    index: u8,
    generation: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UdpError {
    Unknown,
    SocketsFull,
    PortsExhausted,
    TooLarge,
    QueueFull,
}

#[derive(Debug)]
struct Socket {
    generation: u32,
    port: u16,
    incoming: VecDeque<(SocketAddr, Vec<u8>)>,
    outgoing: VecDeque<(SocketAddr, Vec<u8>)>,
}

#[derive(Debug, Default)]
pub struct Sockets {
    table: [Option<Socket>; UDP_SOCKETS_MAX],
    generation: u32,
}

fn copy_bounded(payload: &[u8]) -> Result<Vec<u8>, UdpError> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(payload.len())
        .map_err(|_| UdpError::QueueFull)?;
    copy.extend_from_slice(payload);
    Ok(copy)
}

impl Sockets {
    pub fn port_taken(&self, port: u16) -> bool {
        self.table
            .iter()
            .flatten()
            .any(|socket| socket.port == port)
    }

    pub fn bind(&mut self, port: u16) -> Result<UdpId, UdpError> {
        let index = self
            .table
            .iter()
            .position(Option::is_none)
            .ok_or(UdpError::SocketsFull)?;
        self.generation = self.generation.wrapping_add(1);
        let slot = self.table.get_mut(index).ok_or(UdpError::SocketsFull)?;
        *slot = Some(Socket {
            generation: self.generation,
            port,
            incoming: VecDeque::new(),
            outgoing: VecDeque::new(),
        });
        Ok(UdpId {
            index: u8::try_from(index).map_err(|_| UdpError::SocketsFull)?,
            generation: self.generation,
        })
    }

    fn socket(&mut self, id: UdpId) -> Result<&mut Socket, UdpError> {
        self.table
            .get_mut(usize::from(id.index))
            .and_then(Option::as_mut)
            .filter(|socket| socket.generation == id.generation)
            .ok_or(UdpError::Unknown)
    }

    pub fn close(&mut self, id: UdpId) -> Result<(), UdpError> {
        self.socket(id)?;
        if let Some(slot) = self.table.get_mut(usize::from(id.index)) {
            *slot = None;
        }
        Ok(())
    }

    pub fn queue(&mut self, id: UdpId, remote: SocketAddr, payload: &[u8]) -> Result<(), UdpError> {
        let socket = self.socket(id)?;
        if socket.outgoing.len() >= UDP_QUEUE_DATAGRAMS_MAX {
            return Err(UdpError::QueueFull);
        }
        socket.outgoing.push_back((remote, copy_bounded(payload)?));
        Ok(())
    }

    pub fn deliver(&mut self, from: SocketAddr, port: u16, payload: &[u8]) -> Result<(), Refused> {
        let socket = self
            .table
            .iter_mut()
            .flatten()
            .find(|socket| socket.port == port)
            .ok_or(Refused::NoListener)?;
        if socket.incoming.len() >= UDP_QUEUE_DATAGRAMS_MAX && !sim_canary!("udp-queue-unbounded") {
            return Err(Refused::QueueFull);
        }
        socket
            .incoming
            .push_back((from, copy_bounded(payload).map_err(|_| Refused::QueueFull)?));
        Ok(())
    }

    pub fn take(
        &mut self,
        id: UdpId,
        into: &mut [u8],
    ) -> Result<Option<(usize, SocketAddr)>, UdpError> {
        let socket = self.socket(id)?;
        let Some((from, datagram)) = socket.incoming.front() else {
            return Ok(None);
        };
        let Some(target) = into.get_mut(..datagram.len()) else {
            return Err(UdpError::TooLarge);
        };
        target.copy_from_slice(datagram);
        let result = (datagram.len(), *from);
        socket.incoming.pop_front();
        Ok(Some(result))
    }

    pub fn has_outgoing(&self) -> bool {
        self.table
            .iter()
            .flatten()
            .any(|socket| !socket.outgoing.is_empty())
    }

    pub fn next_outgoing(&self) -> Option<(u16, SocketAddr, &[u8])> {
        self.table.iter().flatten().find_map(|socket| {
            socket
                .outgoing
                .front()
                .map(|(remote, payload)| (socket.port, *remote, payload.as_slice()))
        })
    }

    pub fn pop_outgoing(&mut self) {
        if let Some(socket) = self
            .table
            .iter_mut()
            .flatten()
            .find(|socket| !socket.outgoing.is_empty())
        {
            socket.outgoing.pop_front();
        }
    }
}
