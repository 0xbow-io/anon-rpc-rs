use std::sync::Arc;

use poll_loop::Net;
use tls_client_floor::Entropy;
use x509_verify::DateTime;

use crate::pool::Pool;

pub(crate) struct SeamEntropy {
    net: Arc<dyn Net>,
    pool: Pool,
}

impl SeamEntropy {
    pub(crate) fn new(net: Arc<dyn Net>) -> SeamEntropy {
        let pool = Pool::filled(&*net);
        SeamEntropy { net, pool }
    }
}

impl Entropy for SeamEntropy {
    fn fill(&self, out: &mut [u8]) -> bool {
        self.pool.take(out) || self.net.fill_entropy(out).is_ok()
    }
}

pub(crate) fn date_time(seconds: u64) -> DateTime {
    let days = seconds / 86_400;
    let rest = seconds % 86_400;
    let shifted = days + 719_468;
    let era = shifted / 146_097;
    let day_of_era = shifted % 146_097;
    let year_of_era =
        (day_of_era - day_of_era / 1460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let month_from_march = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * month_from_march + 2) / 5 + 1;
    let month = if month_from_march < 10 {
        month_from_march + 3
    } else {
        month_from_march - 9
    };
    let year = year_of_era + era * 400 + u64::from(month <= 2);
    let narrow = |value: u64| u8::try_from(value).unwrap_or(u8::MAX);
    DateTime {
        year: u16::try_from(year).unwrap_or(u16::MAX),
        month: narrow(month),
        day: narrow(day),
        hour: narrow(rest / 3600),
        minute: narrow(rest % 3600 / 60),
        second: narrow(rest % 60),
    }
}
