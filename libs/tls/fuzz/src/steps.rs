use std::collections::BTreeMap;

use tls_client::{CipherSuite, Client, Error, NamedGroup, Provider, Status};

#[derive(Clone, Debug, PartialEq, Eq)]
struct View {
    status: Status,
    error: Option<Error>,
    group: Option<NamedGroup>,
    suite: Option<CipherSuite>,
    plaintext: bool,
    output: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Effect {
    Input {
        given: usize,
        taken: Result<usize, Error>,
    },
    Read {
        room: usize,
        taken: Result<usize, Error>,
    },
    Write {
        given: usize,
        taken: Result<usize, Error>,
    },
    Close,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Step {
    pre: View,
    effect: Effect,
    post: View,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Steps {
    pub taken: BTreeMap<(Kind, Kind), u64>,
    faults: [u64; FAULTS.len()],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Handshaking,
    Connected,
    Closed,
    Failed,
}

pub const CHANGES: [(Kind, Kind); 9] = [
    (Kind::Handshaking, Kind::Handshaking),
    (Kind::Handshaking, Kind::Connected),
    (Kind::Handshaking, Kind::Closed),
    (Kind::Handshaking, Kind::Failed),
    (Kind::Connected, Kind::Connected),
    (Kind::Connected, Kind::Closed),
    (Kind::Connected, Kind::Failed),
    (Kind::Closed, Kind::Closed),
    (Kind::Failed, Kind::Failed),
];

const FAULTS: [(&str, Fault); 6] = [
    ("data before the server is authenticated", |s| {
        s.post.plaintext |= s.post.status == Status::Handshaking;
    }),
    ("a failed client recovers", |s| {
        if s.pre.status == Status::Failed {
            s.post.status = Status::Handshaking;
            s.post.error = None;
        }
    }),
    ("a close that does nothing", |s| {
        if matches!(s.effect, Effect::Close) && s.pre.status != Status::Failed {
            s.post = s.pre.clone();
            s.post.status = Status::Handshaking;
        }
    }),
    ("queued output is lost", |s| {
        if !s.pre.output.is_empty() {
            s.post.output.truncate(s.pre.output.len() - 1);
        }
    }),
    ("more octets taken than given", |s| {
        if let Effect::Input {
            given,
            taken: Ok(n),
        } = &mut s.effect
        {
            *n = *given + 1;
        }
    }),
    ("a suite without a connection", |s| {
        s.post.suite = match s.post.suite {
            None => Some(CipherSuite::DEFAULT[0]),
            Some(_) => None,
        };
    }),
];

type Fault = fn(&mut Step);

const fn kind(s: Status) -> Kind {
    match s {
        Status::Handshaking => Kind::Handshaking,
        Status::Connected => Kind::Connected,
        Status::Closed => Kind::Closed,
        Status::Failed => Kind::Failed,
    }
}

fn require(holds: bool, rule: &'static str) -> Result<(), &'static str> {
    if holds { Ok(()) } else { Err(rule) }
}

fn anytime(v: &View) -> Result<(), &'static str> {
    let connected = v.status == Status::Connected;
    require(
        v.error.is_some() == (v.status == Status::Failed),
        "an error exactly on failure",
    )?;
    require(v.group.is_some() == connected, "a group while connected")?;
    require(v.suite.is_some() == connected, "a suite while connected")?;
    require(
        !(v.plaintext && v.status == Status::Handshaking),
        "no application data during the handshake",
    )
}

fn step(s: &Step) -> Result<(), &'static str> {
    let Step { pre, effect, post } = s;
    anytime(pre)?;
    anytime(post)?;
    let same = pre.status == post.status && pre.error == post.error;
    let ended = matches!(pre.status, Status::Failed | Status::Closed);
    require(
        post.output.starts_with(&pre.output),
        "a call only appends to the output",
    )?;
    if ended {
        require(same, "an ended client stays as it is")?;
        require(post.output == pre.output, "an ended client sends nothing")?;
    }
    if pre.status == Status::Connected && post.status == Status::Connected {
        require(
            pre.group == post.group && pre.suite == post.suite,
            "the negotiated group and suite stay",
        )?;
    }
    require(
        pre.status == Status::Connected
            || post.status != Status::Connected
            || matches!(effect, Effect::Input { taken: Ok(_), .. }),
        "only input connects",
    )?;
    allowed(pre, effect, post)
}

fn allowed(pre: &View, effect: &Effect, post: &View) -> Result<(), &'static str> {
    let same = pre.status == post.status && pre.error == post.error;
    let ended = matches!(pre.status, Status::Failed | Status::Closed);
    match *effect {
        Effect::Input {
            given,
            taken: Ok(n),
        } => {
            require(!ended, "an ended client takes no input")?;
            require(n <= given, "input takes at most what it is given")?;
            require(
                n == given || post.plaintext,
                "input stops early only for application data",
            )?;
            require(
                matches!(post.status, Status::Handshaking | Status::Connected)
                    && !(pre.status == Status::Connected && post.status == Status::Handshaking),
                "input moves the client forward",
            )
        }
        Effect::Input { taken: Err(e), .. } => require(
            post.error == Some(e) || (pre.status == Status::Closed && e == Error::Closed),
            "input reports the client's error",
        ),
        Effect::Read { room, taken } => {
            require(same, "reading changes no status")?;
            require(post.output == pre.output, "reading sends nothing")?;
            match taken {
                Ok(n) => {
                    require(n <= room, "read fills at most its buffer")?;
                    require(n == 0 || pre.plaintext, "read returns waiting data only")
                }
                Err(e) => require(pre.error == Some(e), "read reports the client's error"),
            }
        }
        Effect::Write {
            given,
            taken: Ok(n),
        } => {
            require(
                pre.status == Status::Connected,
                "only a connected client writes",
            )?;
            require(same, "writing keeps the client connected")?;
            require(
                n <= given && (n > 0 || given == 0),
                "write makes progress within its data",
            )
        }
        Effect::Write { taken: Err(e), .. } => require(
            post.error == Some(e) || (same && matches!(e, Error::Closed | Error::BufferFull)),
            "write reports the client's error",
        ),
        Effect::Close => require(
            post.status == Status::Closed || pre.status == Status::Failed,
            "close ends a live client",
        ),
    }
}

impl Steps {
    pub fn faults(&self) -> impl Iterator<Item = (&'static str, u64)> {
        FAULTS.iter().map(|(name, _)| *name).zip(self.faults)
    }

    fn record(&mut self, s: &Step) {
        if let Err(rule) = step(s) {
            panic!("a step broke \"{rule}\": {s:?}");
        }
        for ((name, plant), armed) in FAULTS.iter().zip(&mut self.faults) {
            let mut planted = s.clone();
            plant(&mut planted);
            if planted == *s {
                continue;
            }
            *armed += 1;
            assert!(
                step(&planted).is_err(),
                "the check passed \"{name}\": {planted:?}"
            );
        }
        *self
            .taken
            .entry((kind(s.pre.status), kind(s.post.status)))
            .or_default() += 1;
    }

    pub fn add(&mut self, other: &Self) {
        for (k, n) in &other.taken {
            *self.taken.entry(*k).or_default() += n;
        }
        for (a, b) in self.faults.iter_mut().zip(other.faults) {
            *a += b;
        }
    }
}

pub struct Checked<'c, P: Provider, V> {
    client: Client<'c, P, V>,
    steps: Steps,
}

impl<'c, P: tls_client::prf::PrfProvider, V: tls_client::verify::Authenticator<P>>
    Checked<'c, P, V>
{
    pub fn new(client: Client<'c, P, V>) -> Self {
        Self {
            client,
            steps: Steps::default(),
        }
    }

    pub const fn client(&self) -> &Client<'c, P, V> {
        &self.client
    }

    fn view(&self) -> View {
        View {
            status: self.client.status(),
            error: self.client.error(),
            group: self.client.negotiated_group(),
            suite: self.client.cipher_suite(),
            plaintext: self.client.has_plaintext(),
            output: self.client.output().to_vec(),
        }
    }

    fn call(&mut self, call: impl FnOnce(&mut Client<'c, P, V>) -> Effect) {
        let pre = self.view();
        let effect = call(&mut self.client);
        let post = self.view();
        self.steps.record(&Step { pre, effect, post });
    }

    pub fn input(&mut self, data: &[u8]) -> Result<usize, Error> {
        let mut taken = Ok(0);
        self.call(|c| {
            taken = c.input(data);
            Effect::Input {
                given: data.len(),
                taken,
            }
        });
        taken
    }

    pub fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        let mut taken = Ok(0);
        self.call(|c| {
            taken = c.read(out);
            Effect::Read {
                room: out.len(),
                taken,
            }
        });
        taken
    }

    pub fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        let mut taken = Ok(0);
        self.call(|c| {
            taken = c.write(data);
            Effect::Write {
                given: data.len(),
                taken,
            }
        });
        taken
    }

    pub fn take_output(&mut self) -> Vec<u8> {
        let out = self.client.output().to_vec();
        self.client.consume_output(out.len());
        out
    }

    pub fn finish(mut self) -> Steps {
        for _ in 0..2 {
            self.call(|c| {
                c.close();
                Effect::Close
            });
        }
        assert!(self.input(&[0]).is_err(), "an ended client takes no input");
        assert!(self.write(&[0]).is_err(), "an ended client writes nothing");
        self.steps
    }
}
