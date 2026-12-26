use anon_rpc_tor_sim_arti::kinds;

fn main() {
    std::fs::write(kinds::VECTORS, kinds::render()).expect("write the kind vectors");
}
