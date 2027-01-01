use super::error::Part;

pub const SIGNERS: usize = 3;

pub const QUORUM: usize = 2;

pub struct Signer {
    pub api_base: &'static str,
    pub serves_gzip: bool,
    pub key: [u8; 32],
}

pub struct Contract {
    pub address: &'static str,
    pub raw: [u8; 32],
    pub part: Part,
}

pub struct Network {
    pub chain_id: &'static str,
    pub signers: [Signer; SIGNERS],
    pub rpc_base: &'static str,
    pub directory: Contract,
    pub performance: Contract,
    pub mixnet: Contract,
}

pub const MAINNET: Network = Network {
    chain_id: "nyx",
    signers: [
        Signer {
            api_base: "https://nym-api-signer-1.nymtech.net/api",
            serves_gzip: false,
            key: [
                68, 195, 186, 230, 86, 98, 138, 97, 149, 3, 123, 29, 196, 122, 13, 27, 173, 132,
                43, 229, 88, 132, 242, 113, 238, 233, 169, 133, 130, 167, 12, 211,
            ],
        },
        Signer {
            api_base: "https://nym-api-signer-2.nymtech.net/api",
            serves_gzip: false,
            key: [
                24, 40, 34, 90, 248, 47, 177, 252, 188, 67, 117, 92, 101, 217, 40, 1, 128, 164, 58,
                220, 91, 241, 242, 225, 120, 29, 141, 171, 208, 7, 162, 138,
            ],
        },
        Signer {
            api_base: "https://validator.nymtech.net/api",
            serves_gzip: true,
            key: [
                190, 94, 102, 108, 79, 33, 189, 142, 198, 233, 66, 8, 19, 161, 46, 133, 188, 194,
                76, 20, 251, 243, 31, 169, 105, 218, 50, 196, 22, 88, 17, 38,
            ],
        },
    ],
    rpc_base: "https://rpc.nymtech.net",
    directory: Contract {
        address: "n1f53zk7txj5v37s588dyxcav3wd3y6eruymlpuy6dw3nym794c9gql3txua",
        raw: [
            77, 34, 43, 121, 102, 149, 25, 31, 66, 135, 59, 72, 108, 117, 145, 115, 98, 77, 100,
            124, 38, 254, 30, 19, 77, 116, 102, 77, 248, 181, 193, 80,
        ],
        part: Part::DirectorySnapshot,
    },
    performance: Contract {
        address: "n1gjjt4v9hjnnnjlxe6y27twjhf6lsp8vm9ju0g5d308dhavujna9q69n5vp",
        raw: [
            68, 164, 186, 176, 183, 148, 231, 57, 124, 217, 209, 21, 229, 186, 87, 78, 191, 0, 157,
            155, 44, 184, 244, 81, 177, 121, 219, 126, 179, 146, 159, 74,
        ],
        part: Part::PerformanceSnapshot,
    },
    mixnet: Contract {
        address: "n17srjznxl9dvzdkpwpw24gg668wc73val88a6m5ajg6ankwvz9wtst0cznr",
        raw: [
            244, 7, 33, 76, 223, 43, 88, 38, 216, 46, 11, 149, 84, 35, 90, 59, 177, 232, 179, 191,
            57, 251, 173, 211, 178, 70, 187, 59, 57, 130, 43, 151,
        ],
        part: Part::Proof,
    },
};
