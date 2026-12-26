#[expect(
    clippy::disallowed_types,
    reason = "the harness builds each private key once for all its inputs"
)]
use std::sync::OnceLock;

use num_bigint_dig::{BigUint, ModInverse as _};
use rsa::traits::PublicKeyParts as _;
use rsa::{BoxedUint, PrivateKey};

pub struct TestKey {
    pub bits: usize,
    pub p: &'static str,
    pub q: &'static str,
    pub e: u64,
}

pub const KEYS: [TestKey; 7] = [
    TestKey {
        bits: 1024,
        p: "d8e9660fef81068554deb3314df85635c58f52735885349dd98114cd6a3d4dcfca0c36389cccead92bd524d7e5e9e21c323fbae06236d149e948de15579371e3",
        q: "cd8cb0228294071d97e700c6f8dfa69bdfd05bdc571b239e828c10f8c6c7fecc4b1fc1f6dfbd213f3600cbe0750f38716e1a78e9fece8f74efa9ddba48b6be2d",
        e: 65537,
    },
    TestKey {
        bits: 2048,
        p: "d2a272581adc599e7aaed929dda6bb980bcbb1f19eaf1330e831a6555763fb1f74f8530cc7649cda20a6e68ba2c5a2231472c6846e2d533125afab84e87e68d3cebaa5f62de1393de8e19107b0b37ad605293219bdaa4c562b7fc5e6db640edd8dfed37e7669cd393f7c8d93b04293e89205f4a0b9d1bc5d89b1b9f4d68627bd",
        q: "bafad56bbcffe31d6ddb4533e7bbce590f0bd4ad44379f5416f2ed4c268910b24d1df94be2417afede2e5ba3df435914a51f9d1039bb5c946fd38239dc702f3f094f53be31c92741c0f4a550d6dde5e8fbb0e56461a1dd1f6b694f66adc56da4368f5ed85b41a2cb01e85e9ae0d8d48fac496a535c8f974f1a9de329568312d1",
        e: 65537,
    },
    TestKey {
        bits: 2049,
        p: "1d1b9771e4f677d1b71d4d57d344e67a90b266973ea28b4aae5ead4fba066fc72d221d41686d80cbf950cfbb0c3d14c09ecc29a56efa6e313e86d043d51841f8bfb26a3e1cc8ccfde5e5ab358597ebfb255ac509769a445da15474c54c890c25b85586697909e5953cb51d926ca0b6d5d51595ce09d181498a5a43fdd19a58041",
        q: "eeda7b279b0997b8dd51df1b7df8502d60931183ca457114cc13b040cab70c9aa1764c08b6051edd4d7b8efde6d5e471ee2ed94e8b740041b1fa9136e942238ed9b54e450fb44822b2a947377fef60f66e6d7b84168e5bbeb5d105b08f702bd3d65fd118d715973126a365157b1e05cc3c6dae76a27b99e46324dedb86993aad",
        e: 65537,
    },
    TestKey {
        bits: 3072,
        p: "f61f9dd15485430003ff5ec560a16be94a5ac72e5a8e518464f38f9e70782d93f3ce929e623f86abb857f0587b553d10204b975ee99043c9fd938876f9a9ddbe300666689395f8435d2977758b43d3261e677375d4a704904d79db4900f9431fcc4030d241b2a08f4adca57fd23daec804a744edaba592d19df9a43f15d75e869d59d308b298c47a7f063afa1a081c79de307ee8b4ccf272297c7107034637a11d3c5c717e3f3b0493cbc589c0a45b8018740de9516c89700198247e1c33ce47",
        q: "c6ea10e999fee81e0482d71d500cd3045049e6d8ed728a6bafbe9cc81b954152036e41ef2c3fdc609c645f9f507cd3da5a77258b27c8998afb7452525fb39bddf6c9d30d0756495a4be1d71b0c732df326fcc3d64f52d5ecabc9c5a75fad8dab80d4ecdf88f385b9edb63e0528309e4947f8ae8af7dace751c4a784348fb46d7d467226528ba6823d2c5aedebaa7f0c92e56aebeae07de5aa92265749006b648e04cb00a525f53c96bcfae910dbdc5560fabac1885e0d4610d75d3949b35f1d1",
        e: 3,
    },
    TestKey {
        bits: 4096,
        p: "bc24c23ce81c00cdcd96fafccb985c0dd724272415e7c49bae05efd3009a1c53943b118751a19fdf66d8c9eb4e947675f054197ce60b185139a978ed326f2cf9cffd3e6968f1c01745e7c04ba9b7a686577f5008babafe01475acc7da73f61169f230119043aa795d6bbe2c978b90246f12967da972b253daf09b638f047e36f613cf9979809cb8378749cf6373b1258785cd8341723489f4e77ca0289896ed748ad96b6ef480472c40cc1c3014f1a9a360c93293e17eeabbc3f9cbb09469abd9ea8694e6c8968f5cc4f37126f7475be491cf9c14360ce3e4a444aa3bc57c441728d2a909adca4cb56c4cdae9f5594868e78ea8a74d776af136736ad8be22e25",
        q: "b5f71891ad6c56a54ae5ffd5258d82421e7954633f00f0a68a4751bbec5d395a46cea1c87f09eb8c02849481b5cab37b634a6dfcdb8f16fafc36e932b6686a2ae801e124185d164af70a1118ff8bf605a8ac126c2ddaf93a51fb71c6d9fe4e47552830a1dc218457ce994612e1ed57b87e9c1434d43e775931862510a6ef578e0a86e7424ac3c81c010cd9c2acc6959fdde7b4e71728660dfb587a30ceb5cea321c3c59452e233b8da3f49aa6f4f9aecc36c6deb475fe96489ae67c4402500c7c20efe2f8159425e2dcd904b766436aa000378b3c8d6a4f2062da87236a2e7acda8a6de63ca4eea16c505782f170f87f41f8849c6fe711e1bcc9ddf83427ff3b",
        e: 65537,
    },
    TestKey {
        bits: 4104,
        p: "d43732989b7534af3cb8b1f02e1e9fd9f398c4e06569b099bbf0c24cd56fc08b6fb4247006064c569260f40f7350f2686dd561283631eb12f289a080ef0972cd6eb5ba2475ff60b5d224275891f0faf1721a5c10a5c1557674d789282e7842ab94bc9646c16226bc1862a4c168fb5ee7b2734758dc6bf5c53b023e69734e4092b3da70e67160a158b71a972ee2e7c0d0354f39a507219677118bdad829bf45db3341b2651302166d7852be4b09a55b275b7c3ce94c0a0f1292e3ee687f37e846b4b62f61c29d50f9b337fbef1051ac80a424a8a9344213550f06546528a15bf3072bf2389585072c132afdfb01838681dc9086641bfd651340905ece95fd91179",
        q: "c35589e9f3cc907123a8d9eb439941c43802b757e7ac537a734f293ce4a46a6b4172f748a2e2073fbd52775ed8c401d83682241c8d8e413157e620ee9ba6d4fe217662c16730786939a442b4ea6167510f65e08f560446adc03c680caa0e1c8928e019deddf53ba8cc92c2ba1f16ed8a1bc53b488c60077615431747ea419120cdf7b601669c9b5eefa331a346884896daf9281903e63376d686fed14ebb76a0041e4e8877650b5d910ea9f8f3c6309acc0f439e0ca55101a0015e43f55dfe5e15d56a6716fb87bde0addde3c2749f61060d888666c0a7240fd49d6100addc5d5d9c9210ddb8132a6ca8e7d74ad12bd778ec61ad9dc0b1b8de1910bdf1f028af3",
        e: 65537,
    },
    TestKey {
        bits: 8192,
        p: "ef2b688856d6c6dbd657472b7e3bf8b2175b6c9a7c55f25578fbae9313a575488dab8f7b5dd9ee6c75003726ac5c1f9c60617143a8247ad283f55d7626ea3b713adb63f0a673f13cff65d0ee0d485510c79f317f4c3e2706aff28732bf6c5012523b1d3b243d4482defee5364eaacc19cdc1ea555cfe2ffaba40fca8bcc21aa9a8852e6e78c888764506c6594e26e831e669331b1bcf0f531ab38d4ad9c2ffc9856eff706a04fbd9f588a08c3d0c5503168b4378a1894591f34e2991f17934c67562b640786610e80d401aa3defc0c1713817d4fa553ee774aaa046711888ed30f75db072a1296b2c796f3c1afa19f76dcde2d174e4a7086fbc2874030782176a5abae97dee9f3c09948ee53618692dfba4760445fcd4be2a85d7290a0488f4af1920879bafc40f6524b88d719046e60d60e4e4eb10c55fc51ede4e50fc48f681550220ad21c0131256513c804e7819e149b72fa5b26b7c4a41e4b35dcc028cf39b332ce998f08f1dc6f573a41c244fd4a09c8ad2e64c1d298ca480d6670d8db7bb51a3514da4ad4bc2f43f2cda02bb440b2b3a1d3c2621c5c667bfe564a49eaea31adc9c75b6febf0019c3ff951158fed956f3cd0e83029750c4a102a07424ef05e2b1a516b1acfd4768ae660c4664ab89ba572432f7c4ce47a98fe4a360784846aa05a6f14b1897ca584fa9d34e5de0b5ca04a0922dee4db8757a2ceb6eda1",
        q: "d628ba66a3cc86822574607657155ce0572037d9ed50d3a07cb5a7301468d4b0eb772de63a5ef244aecab52fdd809afd398424e75d747e81bcd4a775ca99997b6dede54ceadcaea8348c03c8dd5e92036e22158acf34a9486ab594ece8a41b644f5a1b9317db4cc3cac5eac20c795aaa702bd3a8273264c84c9a60a53e50936078a08c2e1b5e2da76e3f3539ec1c41b1fb0db1670ec0ed14d3857c24201c9193216a4b3e89baf87c13ac10367d5d350b29333e9d29f29cc5fe1a76a268f42da5e3a50cfc3d6ed44656b7eef80c6cbf80b73adc2dbb8b825659d4f8405fe549db8e7408221765823f5ebf63b4ff349490c337a5b90e0df57dbe39bd6f2a9dea53d34f95b5cc8a6c9e181423b36ef0c78a01f8dbe101230a5dd0bdd0109fb326de7853df0feba0c3c100785279f31d0c6a2437b30b563145010b8d218c1433cbb58f8e403cb5749c2bae8641dd6171d28dae3114edca8d258b99016655b0c94db2bb3083c229a7a7e2efbb1651782dac07a4ea1b2e7607268d88fe37befd63c528cbd461096fe4c38aeb74b118bed8cc2073f8914a71192a201bf280790e54c329f47b8df5576fa8457fd6ed062e410d623d5d64028ebfc313fbdb4f710ca314f97fe31f0c8451fcc669958088ce92ffff89d515fd2c9cac112d21a520b8da6667704a53ec772f1427c566e191a0b9fbe2b58142e1b8cf00c89c2381ff430acc89",
        e: 65537,
    },
];

pub const LARGEST: usize = 6;

pub struct Signer {
    pub private: PrivateKey,
    pub modulus: BigUint,
    pub n: Vec<u8>,
    pub e: Vec<u8>,
    pub bits: usize,
    pub large_e: Vec<u8>,
    pub large_d: BigUint,
}

const LARGE_E_TRIES: u32 = 1_000;

#[expect(
    clippy::disallowed_types,
    reason = "the harness builds each private key once for all its inputs"
)]
pub fn signer(index: usize) -> &'static Signer {
    static SIGNERS: [OnceLock<Signer>; KEYS.len()] = [const { OnceLock::new() }; KEYS.len()];
    SIGNERS[index].get_or_init(|| build(&KEYS[index]))
}

fn build(key: &TestKey) -> Signer {
    let hex = |text: &str| BigUint::parse_bytes(text.as_bytes(), 16).expect("the table is hex");
    let (p, q) = (hex(key.p), hex(key.q));
    let modulus = &p * &q;
    let bits = modulus.bits();
    assert_eq!(
        bits, key.bits,
        "the key has the bit length the table states"
    );
    let precision = u32::try_from(p.bits().max(q.bits()).next_multiple_of(64))
        .expect("the primes are under 2^32 bits");
    let boxed = |value: &BigUint| {
        BoxedUint::from_be_slice(&value.to_bytes_be(), precision).expect("the prime fits")
    };
    let private = PrivateKey::from_p_q(boxed(&p), boxed(&q), BoxedUint::from(key.e))
        .expect("the table's primes make a key");
    let n = modulus.to_bytes_be();
    assert_eq!(
        &*private.n().to_be_bytes_trimmed_vartime(),
        &n[..],
        "rsa computes the modulus the primes make"
    );
    let (large_e, large_d) = large_exponent(&p, &q);
    Signer {
        large_e: large_e.to_bytes_be(),
        large_d,
        n,
        e: BigUint::from(key.e).to_bytes_be(),
        bits,
        modulus,
        private,
    }
}

fn large_exponent(p: &BigUint, q: &BigUint) -> (BigUint, BigUint) {
    let one = BigUint::from(1u32);
    let phi = (p - &one) * (q - &one);
    let mut e = (BigUint::from(1u32) << 64) + &one;
    let mut tries = 0;
    while tries < LARGE_E_TRIES {
        if let Some(d) = (&e).mod_inverse(&phi).and_then(|d| d.to_biguint()) {
            return (e, d);
        }
        e += 2u32;
        tries += 1;
    }
    unreachable!("an exponent within {LARGE_E_TRIES} tries is invertible")
}
