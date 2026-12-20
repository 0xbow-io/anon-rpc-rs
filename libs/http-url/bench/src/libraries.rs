use std::hint::black_box;

use url::Position;

pub(crate) trait Library {
    type Url;
    const NAME: &'static str;
    fn parse(input: &str) -> Option<Self::Url>;
    fn join(base: &Self::Url, input: &str) -> Option<Self::Url>;
    fn authority(url: &Self::Url) -> &str;
    fn path_and_query(url: &Self::Url) -> &str;
    fn same_origin(a: &Self::Url, b: &Self::Url) -> bool;
    fn without_fragment(url: &Self::Url) -> Self::Url;
}

pub(crate) struct HttpUrl;

impl Library for HttpUrl {
    type Url = http_url::Url;
    const NAME: &'static str = "http-url";

    fn parse(input: &str) -> Option<Self::Url> {
        http_url::Url::parse(input).ok()
    }

    fn join(base: &Self::Url, input: &str) -> Option<Self::Url> {
        base.join(input).ok()
    }

    fn authority(url: &Self::Url) -> &str {
        url.authority()
    }

    fn path_and_query(url: &Self::Url) -> &str {
        url.path_and_query()
    }

    fn same_origin(a: &Self::Url, b: &Self::Url) -> bool {
        a.same_origin(b)
    }

    fn without_fragment(url: &Self::Url) -> Self::Url {
        url.without_fragment()
    }
}

pub(crate) struct UrlCrate;

impl Library for UrlCrate {
    type Url = url::Url;
    const NAME: &'static str = "url";

    fn parse(input: &str) -> Option<Self::Url> {
        url::Url::parse(input).ok()
    }

    fn join(base: &Self::Url, input: &str) -> Option<Self::Url> {
        base.join(input).ok()
    }

    fn authority(url: &Self::Url) -> &str {
        &url[Position::BeforeHost..Position::AfterPort]
    }

    fn path_and_query(url: &Self::Url) -> &str {
        &url[Position::BeforePath..Position::AfterQuery]
    }

    fn same_origin(a: &Self::Url, b: &Self::Url) -> bool {
        a.origin() == b.origin()
    }

    fn without_fragment(url: &Self::Url) -> Self::Url {
        let mut url = url.clone();
        url.set_fragment(None);
        url
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Op {
    Parse,
    Join(&'static str),
    Authority,
    PathAndQuery,
    SameOrigin,
    WithoutFragment,
}

pub(crate) struct Case {
    pub(crate) name: &'static str,
    pub(crate) op: Op,
    pub(crate) inputs: Vec<String>,
}

pub(crate) struct Prepared<'a, L: Library> {
    case: &'a Case,
    base: Option<L::Url>,
    urls: Vec<L::Url>,
}

impl<'a, L: Library> Prepared<'a, L> {
    pub(crate) fn new(case: &'a Case) -> Self {
        let base = match case.op {
            Op::Join(base) => Some(L::parse(base).expect("a base both crates read")),
            _ => None,
        };
        let urls = match case.op {
            Op::Parse | Op::Join(_) => Vec::new(),
            _ => case
                .inputs
                .iter()
                .map(|input| L::parse(input).expect("an accessor input both crates read"))
                .collect(),
        };
        Self { case, base, urls }
    }

    pub(crate) fn ops(&self) -> u64 {
        self.case.inputs.len() as u64
    }

    pub(crate) fn accepted(&self) -> u64 {
        let base = self.base.as_ref();
        let accepted = self.case.inputs.iter().filter(|input| match base {
            Some(base) => L::join(base, input).is_some(),
            None => L::parse(input).is_some(),
        });
        accepted.count() as u64
    }

    pub(crate) fn pass(&self) -> u64 {
        let mut sum: u64 = 0;
        match (self.case.op, self.base.as_ref()) {
            (Op::Join(_), Some(base)) => {
                for input in &self.case.inputs {
                    sum += u64::from(black_box(L::join(base, black_box(input))).is_some());
                }
            }
            (Op::Parse | Op::Join(_), _) => {
                for input in &self.case.inputs {
                    sum += u64::from(black_box(L::parse(black_box(input))).is_some());
                }
            }
            _ => sum = self.accessor_pass(),
        }
        sum
    }

    fn accessor_pass(&self) -> u64 {
        let mut sum: u64 = 0;
        let others = self.urls.iter().cycle().skip(1);
        for (url, other) in self.urls.iter().zip(others) {
            let url = black_box(url);
            sum += match self.case.op {
                Op::Authority => L::authority(url).len() as u64,
                Op::PathAndQuery => L::path_and_query(url).len() as u64,
                Op::SameOrigin => u64::from(L::same_origin(url, black_box(other))),
                _ => {
                    black_box(L::without_fragment(url));
                    1
                }
            };
        }
        sum
    }
}
