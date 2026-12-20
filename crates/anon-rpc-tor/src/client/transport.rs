use core::net::SocketAddr;

use tls_client::link::{LinkClient, LinkConfig, LinkVerifier};
use tls_client::prf::PrfProvider;
use x509_verify::DateTime;

use crate::conn::{Tls, TlsFailure, random_hostname};
use crate::rng::Drbg;

pub trait Transport {
    type Tls: Tls;

    fn start(
        &mut self,
        address: SocketAddr,
        rng: &mut Drbg,
        wall_s: u64,
    ) -> Result<Self::Tls, TlsFailure>;
}

pub struct LinkTransport<'c, P: PrfProvider> {
    provider: &'c P,
}

impl<'c, P: PrfProvider> LinkTransport<'c, P> {
    pub fn new(provider: &'c P) -> Self {
        Self { provider }
    }
}

impl<'c, P: PrfProvider> Transport for LinkTransport<'c, P> {
    type Tls = LinkClient<'c, P, LinkVerifier>;

    fn start(
        &mut self,
        _address: SocketAddr,
        rng: &mut Drbg,
        wall_s: u64,
    ) -> Result<Self::Tls, TlsFailure> {
        let hostname = random_hostname(rng).map_err(|_| TlsFailure)?;
        let config = LinkConfig {
            verifier: LinkVerifier::new(),
            time: date_time(wall_s),
        };
        LinkClient::new(self.provider, config, &hostname).map_err(|_| TlsFailure)
    }
}

const SECONDS_PER_DAY: u64 = 86_400;
const DAYS_PER_ERA: u64 = 146_097;
const UNIX_EPOCH_DAYS_FROM_ERA: u64 = 719_468;

pub(crate) struct Civil {
    pub(crate) year: u16,
    pub(crate) month: u8,
    pub(crate) day: u8,
    pub(crate) hour: u8,
    pub(crate) minute: u8,
    pub(crate) second: u8,
}

pub(crate) fn civil(unix_s: u64) -> Civil {
    let days = unix_s / SECONDS_PER_DAY + UNIX_EPOCH_DAYS_FROM_ERA;
    let rem_s = unix_s % SECONDS_PER_DAY;
    let era = days / DAYS_PER_ERA;
    let day_of_era = days - era * DAYS_PER_ERA;
    let year_of_era =
        (day_of_era - day_of_era / 1_460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let month_index = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * month_index + 2) / 5 + 1;
    let month = if month_index < 10 {
        month_index + 3
    } else {
        month_index - 9
    };
    let year = year_of_era + era * 400 + u64::from(month <= 2);
    Civil {
        year: u16::try_from(year).unwrap_or(u16::MAX),
        month: u8::try_from(month).unwrap_or(1),
        day: u8::try_from(day).unwrap_or(1),
        hour: u8::try_from(rem_s / 3_600).unwrap_or(0),
        minute: u8::try_from(rem_s / 60 % 60).unwrap_or(0),
        second: u8::try_from(rem_s % 60).unwrap_or(0),
    }
}

pub fn date_time(wall_s: u64) -> DateTime {
    let civil = civil(wall_s);
    DateTime {
        year: civil.year,
        month: civil.month,
        day: civil.day,
        hour: civil.hour,
        minute: civil.minute,
        second: civil.second,
    }
}
