use anon_rpc_tor_sim_arti::targets;

fn main() {
    std::fs::write(targets::VECTORS, targets::render()).expect("write the target vectors");
}
