pub(crate) const PARAMS_LINE_MAX: usize = 1024;

pub(crate) const CC_ALG_VEGAS: i32 = 2;

pub(crate) const CIRCUIT_WINDOW_CELLS_MAX: u16 = 1000;
pub(crate) const CIRCUIT_WINDOW_INCREMENT_CELLS: u16 = 100;
pub(crate) const STREAM_WINDOW_CELLS_MAX: u16 = 500;
pub(crate) const STREAM_WINDOW_INCREMENT_CELLS: u16 = 50;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamsError {
    TooManyParams,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Range {
    default: i32,
    min: i32,
    max: i32,
}

const fn range(default: i32, min: i32, max: i32) -> Range {
    assert!(min <= default);
    assert!(default <= max);
    Range { default, min, max }
}

const CC_ALG: Range = range(2, 0, 2);
const CC_CWND_FULL_GAP: Range = range(4444, 0, i16::MAX as i32);
const CC_CWND_FULL_MINPCT: Range = range(25, 0, 100);
const CC_CWND_FULL_PER_CWND: Range = range(1, 0, 1);
const CC_CWND_INIT: Range = range(4 * 31, 31, 10_000);
const CC_CWND_INC_PCT_SS: Range = range(50, 1, 500);
const CC_CWND_INC: Range = range(31, 1, 1000);
const CC_CWND_INC_RATE: Range = range(1, 1, 250);
const CC_CWND_MIN: Range = range(31, 31, 1000);
const CC_CWND_MAX: Range = range(i32::MAX, 500, i32::MAX);
const CC_EWMA_CWND_PCT: Range = range(50, 1, 255);
const CC_EWMA_MAX: Range = range(10, 2, i32::MAX);
const CC_EWMA_SS: Range = range(2, 2, i32::MAX);
const CC_RTT_RESET_PCT: Range = range(100, 0, 100);
const CC_SENDME_INC: Range = range(31, 1, 254);
const CC_SS_MAX: Range = range(5000, 500, i32::MAX);
const CC_VEGAS_ALPHA_EXIT: Range = range(3 * 62, 0, 1000);
const CC_VEGAS_BETA_EXIT: Range = range(4 * 62, 0, 1000);
const CC_VEGAS_DELTA_EXIT: Range = range(5 * 62, 0, 1000);
const CC_VEGAS_GAMMA_EXIT: Range = range(3 * 62, 0, 1000);
const CC_VEGAS_ALPHA_ONION: Range = range(3 * 62, 0, 1000);
const CC_VEGAS_BETA_ONION: Range = range(6 * 62, 0, 1000);
const CC_VEGAS_DELTA_ONION: Range = range(7 * 62, 0, 1000);
const CC_VEGAS_GAMMA_ONION: Range = range(4 * 62, 0, 1000);
const CC_SSCAP_EXIT: Range = range(600, 100, i32::MAX);
const CC_SSCAP_ONION: Range = range(475, 100, i32::MAX);
const CC_XOFF_CLIENT: Range = range(500, 1, 10_000);
const CC_XOFF_EXIT: Range = range(500, 1, 10_000);
const CC_XON_RATE: Range = range(500, 1, 5000);
const CC_XON_CHANGE_PCT: Range = range(25, 1, 99);
const CC_XON_EWMA_CNT: Range = range(2, 2, 100);
const CIRCWINDOW: Range = range(1000, 100, 1000);
const SENDME_ACCEPT_MIN_VERSION: Range = range(0, 0, 255);
const SENDME_EMIT_MIN_VERSION: Range = range(0, 0, 255);

const _: () = assert!(CIRCWINDOW.max == CIRCUIT_WINDOW_CELLS_MAX as i32);
const _: () = assert!(CIRCUIT_WINDOW_INCREMENT_CELLS <= CIRCUIT_WINDOW_CELLS_MAX);
const _: () = assert!(STREAM_WINDOW_INCREMENT_CELLS <= STREAM_WINDOW_CELLS_MAX);
const _: () = assert!(CC_SENDME_INC.max < u8::MAX as i32);
const _: () = assert!(CC_SENDME_INC.min > 0);
const _: () = assert!(CC_CWND_INC_RATE.min > 0);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NetParams {
    cc_alg: i32,
    cc_cwnd_full_gap: i32,
    cc_cwnd_full_minpct: i32,
    cc_cwnd_full_per_cwnd: i32,
    cc_cwnd_init: i32,
    cc_cwnd_inc_pct_ss: i32,
    cc_cwnd_inc: i32,
    cc_cwnd_inc_rate: i32,
    cc_cwnd_min: i32,
    cc_cwnd_max: i32,
    cc_ewma_cwnd_pct: i32,
    cc_ewma_max: i32,
    cc_ewma_ss: i32,
    cc_rtt_reset_pct: i32,
    cc_sendme_inc: i32,
    cc_ss_max: i32,
    cc_vegas_alpha_exit: i32,
    cc_vegas_beta_exit: i32,
    cc_vegas_delta_exit: i32,
    cc_vegas_gamma_exit: i32,
    cc_vegas_alpha_onion: i32,
    cc_vegas_beta_onion: i32,
    cc_vegas_delta_onion: i32,
    cc_vegas_gamma_onion: i32,
    cc_sscap_exit: i32,
    cc_sscap_onion: i32,
    cc_xoff_client: i32,
    cc_xoff_exit: i32,
    cc_xon_rate: i32,
    cc_xon_change_pct: i32,
    cc_xon_ewma_cnt: i32,
    circwindow: i32,
    sendme_accept_min_version: i32,
    sendme_emit_min_version: i32,
}

impl Default for NetParams {
    fn default() -> Self {
        Self::DEFAULTS
    }
}

impl NetParams {
    pub const DEFAULTS: Self = Self {
        cc_alg: CC_ALG.default,
        cc_cwnd_full_gap: CC_CWND_FULL_GAP.default,
        cc_cwnd_full_minpct: CC_CWND_FULL_MINPCT.default,
        cc_cwnd_full_per_cwnd: CC_CWND_FULL_PER_CWND.default,
        cc_cwnd_init: CC_CWND_INIT.default,
        cc_cwnd_inc_pct_ss: CC_CWND_INC_PCT_SS.default,
        cc_cwnd_inc: CC_CWND_INC.default,
        cc_cwnd_inc_rate: CC_CWND_INC_RATE.default,
        cc_cwnd_min: CC_CWND_MIN.default,
        cc_cwnd_max: CC_CWND_MAX.default,
        cc_ewma_cwnd_pct: CC_EWMA_CWND_PCT.default,
        cc_ewma_max: CC_EWMA_MAX.default,
        cc_ewma_ss: CC_EWMA_SS.default,
        cc_rtt_reset_pct: CC_RTT_RESET_PCT.default,
        cc_sendme_inc: CC_SENDME_INC.default,
        cc_ss_max: CC_SS_MAX.default,
        cc_vegas_alpha_exit: CC_VEGAS_ALPHA_EXIT.default,
        cc_vegas_beta_exit: CC_VEGAS_BETA_EXIT.default,
        cc_vegas_delta_exit: CC_VEGAS_DELTA_EXIT.default,
        cc_vegas_gamma_exit: CC_VEGAS_GAMMA_EXIT.default,
        cc_vegas_alpha_onion: CC_VEGAS_ALPHA_ONION.default,
        cc_vegas_beta_onion: CC_VEGAS_BETA_ONION.default,
        cc_vegas_delta_onion: CC_VEGAS_DELTA_ONION.default,
        cc_vegas_gamma_onion: CC_VEGAS_GAMMA_ONION.default,
        cc_sscap_exit: CC_SSCAP_EXIT.default,
        cc_sscap_onion: CC_SSCAP_ONION.default,
        cc_xoff_client: CC_XOFF_CLIENT.default,
        cc_xoff_exit: CC_XOFF_EXIT.default,
        cc_xon_rate: CC_XON_RATE.default,
        cc_xon_change_pct: CC_XON_CHANGE_PCT.default,
        cc_xon_ewma_cnt: CC_XON_EWMA_CNT.default,
        circwindow: CIRCWINDOW.default,
        sendme_accept_min_version: SENDME_ACCEPT_MIN_VERSION.default,
        sendme_emit_min_version: SENDME_EMIT_MIN_VERSION.default,
    };

    pub fn from_pairs(pairs: &[(&str, i32)]) -> Result<Self, ParamsError> {
        if pairs.len() > PARAMS_LINE_MAX {
            return Err(ParamsError::TooManyParams);
        }
        let mut params = Self::DEFAULTS;
        for &(name, value) in pairs {
            if let Some((slot, range)) = params.slot(name) {
                *slot = value.clamp(range.min, range.max);
            }
        }
        Ok(params)
    }

    pub fn get(&self, name: &str) -> Option<i32> {
        let mut copy = *self;
        copy.slot(name).map(|(value, _)| *value)
    }

    fn slot(&mut self, name: &str) -> Option<(&mut i32, Range)> {
        Some(match name {
            "cc_alg" => (&mut self.cc_alg, CC_ALG),
            "cc_cwnd_full_gap" => (&mut self.cc_cwnd_full_gap, CC_CWND_FULL_GAP),
            "cc_cwnd_full_minpct" => (&mut self.cc_cwnd_full_minpct, CC_CWND_FULL_MINPCT),
            "cc_cwnd_full_per_cwnd" => (&mut self.cc_cwnd_full_per_cwnd, CC_CWND_FULL_PER_CWND),
            "cc_cwnd_init" => (&mut self.cc_cwnd_init, CC_CWND_INIT),
            "cc_cwnd_inc_pct_ss" => (&mut self.cc_cwnd_inc_pct_ss, CC_CWND_INC_PCT_SS),
            "cc_cwnd_inc" => (&mut self.cc_cwnd_inc, CC_CWND_INC),
            "cc_cwnd_inc_rate" => (&mut self.cc_cwnd_inc_rate, CC_CWND_INC_RATE),
            "cc_cwnd_min" => (&mut self.cc_cwnd_min, CC_CWND_MIN),
            "cc_cwnd_max" => (&mut self.cc_cwnd_max, CC_CWND_MAX),
            "cc_ewma_cwnd_pct" => (&mut self.cc_ewma_cwnd_pct, CC_EWMA_CWND_PCT),
            "cc_ewma_max" => (&mut self.cc_ewma_max, CC_EWMA_MAX),
            "cc_ewma_ss" => (&mut self.cc_ewma_ss, CC_EWMA_SS),
            "cc_rtt_reset_pct" => (&mut self.cc_rtt_reset_pct, CC_RTT_RESET_PCT),
            "cc_sendme_inc" => (&mut self.cc_sendme_inc, CC_SENDME_INC),
            "cc_ss_max" => (&mut self.cc_ss_max, CC_SS_MAX),
            "cc_vegas_alpha_exit" => (&mut self.cc_vegas_alpha_exit, CC_VEGAS_ALPHA_EXIT),
            "cc_vegas_beta_exit" => (&mut self.cc_vegas_beta_exit, CC_VEGAS_BETA_EXIT),
            "cc_vegas_delta_exit" => (&mut self.cc_vegas_delta_exit, CC_VEGAS_DELTA_EXIT),
            "cc_vegas_gamma_exit" => (&mut self.cc_vegas_gamma_exit, CC_VEGAS_GAMMA_EXIT),
            "cc_vegas_alpha_onion" => (&mut self.cc_vegas_alpha_onion, CC_VEGAS_ALPHA_ONION),
            "cc_vegas_beta_onion" => (&mut self.cc_vegas_beta_onion, CC_VEGAS_BETA_ONION),
            "cc_vegas_delta_onion" => (&mut self.cc_vegas_delta_onion, CC_VEGAS_DELTA_ONION),
            "cc_vegas_gamma_onion" => (&mut self.cc_vegas_gamma_onion, CC_VEGAS_GAMMA_ONION),
            "cc_sscap_exit" => (&mut self.cc_sscap_exit, CC_SSCAP_EXIT),
            "cc_sscap_onion" => (&mut self.cc_sscap_onion, CC_SSCAP_ONION),
            "cc_xoff_client" => (&mut self.cc_xoff_client, CC_XOFF_CLIENT),
            "cc_xoff_exit" => (&mut self.cc_xoff_exit, CC_XOFF_EXIT),
            "cc_xon_rate" => (&mut self.cc_xon_rate, CC_XON_RATE),
            "cc_xon_change_pct" => (&mut self.cc_xon_change_pct, CC_XON_CHANGE_PCT),
            "cc_xon_ewma_cnt" => (&mut self.cc_xon_ewma_cnt, CC_XON_EWMA_CNT),
            "circwindow" => (&mut self.circwindow, CIRCWINDOW),
            "sendme_accept_min_version" => (
                &mut self.sendme_accept_min_version,
                SENDME_ACCEPT_MIN_VERSION,
            ),
            "sendme_emit_min_version" => {
                (&mut self.sendme_emit_min_version, SENDME_EMIT_MIN_VERSION)
            }
            _ => return None,
        })
    }
}

fn cells(value: i32) -> u32 {
    let cells = u32::try_from(value);
    assert!(cells.is_ok());
    cells.unwrap_or(0)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathKind {
    Exit,
    Onion,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CwndParams {
    pub(crate) init_cells: u32,
    pub(crate) inc_pct_ss: u32,
    pub(crate) inc_cells: u32,
    pub(crate) inc_rate: u32,
    pub(crate) cells_min: u32,
    pub(crate) cells_max: u32,
    pub sendme_inc_cells: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RttParams {
    pub ewma_cwnd_pct: u32,
    pub ewma_max: u32,
    pub ewma_ss_max: u32,
    pub(crate) reset_pct: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VegasParams {
    pub(crate) alpha_cells: u32,
    pub(crate) beta_cells: u32,
    pub(crate) delta_cells: u32,
    pub(crate) gamma_cells: u32,
    pub(crate) ss_cap_cells: u32,
    pub(crate) ss_cwnd_cells_max: u32,
    pub full_gap: u32,
    pub(crate) full_pct_min: u32,
    pub(crate) full_per_cwnd: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowParams {
    pub(crate) xoff_client_cells: u32,
    pub(crate) xoff_exit_cells: u32,
    pub(crate) xon_rate_cells: u32,
    pub(crate) xon_change_pct: u32,
    pub(crate) xon_ewma_cnt: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Algorithm {
    FixedWindow,
    Vegas(VegasParams),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CircuitParams {
    algorithm: Algorithm,
    circuit_window_start_cells: u16,
    cwnd: CwndParams,
    rtt: RttParams,
    flow: FlowParams,
}

impl CircuitParams {
    pub fn new(net: &NetParams, kind: PathKind) -> Self {
        let algorithm = if net.cc_alg == CC_ALG_VEGAS {
            Algorithm::Vegas(vegas_params(net, kind))
        } else {
            Algorithm::FixedWindow
        };
        let window = u16::try_from(net.circwindow);
        assert!(window.is_ok());
        let sendme_inc = u8::try_from(net.cc_sendme_inc);
        assert!(sendme_inc.is_ok());
        Self {
            algorithm,
            circuit_window_start_cells: window.unwrap_or(CIRCUIT_WINDOW_CELLS_MAX),
            cwnd: CwndParams {
                init_cells: cells(net.cc_cwnd_init),
                inc_pct_ss: cells(net.cc_cwnd_inc_pct_ss),
                inc_cells: cells(net.cc_cwnd_inc),
                inc_rate: cells(net.cc_cwnd_inc_rate),
                cells_min: cells(net.cc_cwnd_min),
                cells_max: cells(net.cc_cwnd_max),
                sendme_inc_cells: sendme_inc.unwrap_or(1),
            },
            rtt: RttParams {
                ewma_cwnd_pct: cells(net.cc_ewma_cwnd_pct),
                ewma_max: cells(net.cc_ewma_max),
                ewma_ss_max: cells(net.cc_ewma_ss),
                reset_pct: cells(net.cc_rtt_reset_pct),
            },
            flow: FlowParams {
                xoff_client_cells: cells(net.cc_xoff_client),
                xoff_exit_cells: cells(net.cc_xoff_exit),
                xon_rate_cells: cells(net.cc_xon_rate),
                xon_change_pct: cells(net.cc_xon_change_pct),
                xon_ewma_cnt: cells(net.cc_xon_ewma_cnt),
            },
        }
    }

    pub fn use_fixed_window(&mut self) {
        self.algorithm = Algorithm::FixedWindow;
    }

    pub fn congestion_control(&self) -> bool {
        matches!(self.algorithm, Algorithm::Vegas(_))
    }

    pub fn algorithm(&self) -> Algorithm {
        self.algorithm
    }

    pub(crate) fn circuit_window_start_cells(&self) -> u16 {
        self.circuit_window_start_cells
    }

    pub fn cwnd(&self) -> CwndParams {
        self.cwnd
    }

    pub fn rtt(&self) -> RttParams {
        self.rtt
    }

    pub fn flow(&self) -> FlowParams {
        self.flow
    }

    pub(crate) fn set_sendme_inc(&mut self, sendme_inc_cells: u8) {
        assert!(sendme_inc_cells > 0);
        self.cwnd.sendme_inc_cells = sendme_inc_cells;
    }
}

fn vegas_params(net: &NetParams, kind: PathKind) -> VegasParams {
    let (alpha, beta, delta, gamma, ss_cap) = match kind {
        PathKind::Exit => (
            net.cc_vegas_alpha_exit,
            net.cc_vegas_beta_exit,
            net.cc_vegas_delta_exit,
            net.cc_vegas_gamma_exit,
            net.cc_sscap_exit,
        ),
        PathKind::Onion => (
            net.cc_vegas_alpha_onion,
            net.cc_vegas_beta_onion,
            net.cc_vegas_delta_onion,
            net.cc_vegas_gamma_onion,
            net.cc_sscap_onion,
        ),
    };
    VegasParams {
        alpha_cells: cells(alpha),
        beta_cells: cells(beta),
        delta_cells: cells(delta),
        gamma_cells: cells(gamma),
        ss_cap_cells: cells(ss_cap),
        ss_cwnd_cells_max: cells(net.cc_ss_max),
        full_gap: cells(net.cc_cwnd_full_gap),
        full_pct_min: cells(net.cc_cwnd_full_minpct),
        full_per_cwnd: cells(net.cc_cwnd_full_per_cwnd),
    }
}
