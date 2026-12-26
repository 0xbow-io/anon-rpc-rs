pub const HEADER: usize = 4 + 16 + 16;
pub const MAX_REST: usize = 96;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    Equal,
    OneBit,
    Unrelated,
    Truncated,
}

const TOP_BITS: u128 = (1 << 127) | (1 << 63) | (1 << 31) | (1 << 15) | (1 << 7);

const RELATIONS: [Relation; 4] = [
    Relation::Equal,
    Relation::OneBit,
    Relation::Unrelated,
    Relation::Truncated,
];

#[derive(Clone, Debug)]
pub struct Input {
    pub relation: Relation,
    pub bit: u32,
    pub choice: bool,
    pub spare: usize,
    pub a: u128,
    pub b: u128,
    pub first: Vec<u8>,
    pub second: Vec<u8>,
}

impl Input {
    pub fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER];
        let head = data.len().min(HEADER);
        header[..head].copy_from_slice(&data[..head]);
        let rest = &data[head..];
        let first = rest[..rest.len().min(MAX_REST)].to_vec();
        let relation = RELATIONS[usize::from(header[0] % 4)];
        let bit = u32::from(header[1] % 128);
        let choice = header[2] & 1 == 1;
        let spare = usize::from(header[3] % 64);
        let a = u128::from_le_bytes(header[4..20].try_into().expect("16 octets"));
        let raw_b = u128::from_le_bytes(header[20..36].try_into().expect("16 octets"));
        let (b, second) = match relation {
            Relation::Equal => (a, first.clone()),
            Relation::OneBit => {
                let mut second = first.clone();
                if !second.is_empty() {
                    let at = (bit as usize / 8) % second.len();
                    second[at] ^= 1 << (bit % 8);
                }
                (a ^ (1 << bit), second)
            }
            Relation::Unrelated => (
                raw_b,
                raw_b.to_le_bytes()[..usize::from(header[1] % 17)].to_vec(),
            ),
            Relation::Truncated => {
                let mut second = first.clone();
                second.pop();
                (a ^ TOP_BITS, second)
            }
        };
        Self {
            relation,
            bit,
            choice,
            spare,
            a,
            b,
            first,
            second,
        }
    }
}
