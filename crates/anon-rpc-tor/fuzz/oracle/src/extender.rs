// Extract of Arti 0.49 tor-proto src/client/reactor/circuit/extender.rs
// (lines 253-310, `NtorV3Client`'s `handle_server_aux_data`), Copyright (c) The
// Tor Project, Inc., MIT OR Apache-2.0. Edits are listed in README.md.

use crate::congestion;
use crate::{Error, Result};
use tor_cell::relaycell::extend::CircResponseExt;

pub(crate) struct HopSettings {
    pub(crate) ccontrol: congestion::params::CongestionControlParams,
}

pub(crate) struct NtorV3Client;

impl NtorV3Client {
    pub(crate) fn handle_server_aux_data(
        settings: &mut HopSettings,
        data: &Vec<CircResponseExt>,
    ) -> Result<()> {
        // Did we get a `CcResponse` extension?
        let mut cc_response = false;

        // Process all extensions.
        for ext in data {
            match ext {
                CircResponseExt::CcResponse(ack_ext) => {
                    cc_response = true;

                    // Unexpected ACK extension as in if CC is disabled on our side, we would never have
                    // requested it. Reject and circuit must be closed.
                    if !settings.ccontrol.is_enabled() {
                        return Err(Error::HandshakeProto(
                            "Received unexpected ntorv3 CC ack extension".into(),
                        ));
                    }
                    let sendme_inc = ack_ext.sendme_inc();
                    // Invalid increment, reject and circuit must be closed.
                    if !congestion::params::is_sendme_inc_valid(sendme_inc, &settings.ccontrol) {
                        return Err(Error::HandshakeProto(
                            "Received invalid sendme increment in CC ntorv3 extension".into(),
                        ));
                    }
                    // Excellent, we have a negotiated sendme increment. Set it for this circuit.
                    settings
                        .ccontrol
                        .cwnd_params_mut()
                        .set_sendme_inc(sendme_inc);
                }
                // Any other extensions is not expected. Reject and circuit must be closed.
                _ => {
                    return Err(Error::HandshakeProto(
                        "Received unexpected ntorv3 extension".into(),
                    ));
                }
            }
        }

        // If we requested congestion control but did not receive a congestion control response.
        if settings.ccontrol.is_enabled() && !cc_response {
            // The exact behaviour here isn't yet decided:
            // https://gitlab.torproject.org/tpo/core/arti/-/work_items/2670
            //
            // But regardless we need to do something since the client and relay are not in
            // agreement about the circuit options, and the circuit will not work properly.
            // So for now we just close the circuit.
            return Err(Error::HandshakeProto(
                "Requested congestion control but did not receive an ntor-v3 cc response".into(),
            ));
        }

        Ok(())
    }
}
