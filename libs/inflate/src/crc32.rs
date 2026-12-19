const POLYNOMIAL: u32 = 0xedb8_8320;

#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation checks every index"
)]
const TABLES: [[u32; 256]; 8] = {
    let mut tables = [[0; 256]; 8];
    let mut index = 0u32;
    while index < 256 {
        let mut value = index;
        let mut bit = 0;
        while bit < 8 {
            value = if value & 1 == 0 {
                value >> 1
            } else {
                value >> 1 ^ POLYNOMIAL
            };
            bit += 1;
        }
        tables[0][index as usize] = value;
        index += 1;
    }
    let mut table = 1;
    while table < 8 {
        let mut index = 0;
        while index < 256 {
            let previous = tables[table - 1][index];
            tables[table][index] = previous >> 8 ^ tables[0][(previous & 0xff) as usize];
            index += 1;
        }
        table += 1;
    }
    tables
};

#[expect(
    clippy::indexing_slicing,
    reason = "a byte indexes a table of 256 entries, and each table index is below 8"
)]
pub(crate) fn crc32(check: u32, bytes: &[u8]) -> u32 {
    let table = |table: usize, byte: u8| TABLES[table][usize::from(byte)];
    let mut crc = !check;
    let (words, rest) = bytes.as_chunks::<8>();
    for word in words {
        let [b0, b1, b2, b3, b4, b5, b6, b7] = *word;
        let [l0, l1, l2, l3] = (u32::from_le_bytes([b0, b1, b2, b3]) ^ crc).to_le_bytes();
        crc = table(7, l0) ^ table(6, l1) ^ table(5, l2) ^ table(4, l3);
        crc ^= table(3, b4) ^ table(2, b5) ^ table(1, b6) ^ table(0, b7);
    }
    for &byte in rest {
        crc = table(0, crc.to_le_bytes()[0] ^ byte) ^ crc >> 8;
    }
    !crc
}
