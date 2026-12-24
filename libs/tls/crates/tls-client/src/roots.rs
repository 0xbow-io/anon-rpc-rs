use alloc::vec::Vec;

use x509_verify::cert::{Certificate, Name};
use x509_verify::extensions::NameConstraints;
use x509_verify::path::{ReferenceId, TrustAnchor, verify_server};
use x509_verify::scan::{Step, Test, each, position};
use x509_verify::signature::Verifier;
use x509_verify::{DateTime, Error};

use crate::messages::MAX_CERTIFICATES;
use crate::verify::ServerVerifier;

mod applied;

pub use applied::{Applied, MOZILLA_APPLIED, applied_constraints};

enum Octets<'a> {
    Borrowed(&'a [u8]),
    Owned(Vec<u8>),
}

fn octets<'s>(octets: &'s Octets<'_>) -> &'s [u8] {
    match octets {
        Octets::Borrowed(octets) => octets,
        Octets::Owned(octets) => octets,
    }
}

pub struct Root<'a> {
    der: Octets<'a>,
    rdns: Octets<'a>,
    subject: Octets<'a>,
    applied: Option<Octets<'a>>,
}

impl<'a> Root<'a> {
    #[must_use]
    pub const fn prepared(
        der: &'a [u8],
        rdns: &'a [u8],
        subject: &'a [u8],
        applied: Option<&'a [u8]>,
    ) -> Self {
        Self {
            der: Octets::Borrowed(der),
            rdns: Octets::Borrowed(rdns),
            subject: Octets::Borrowed(subject),
            applied: match applied {
                Some(applied) => Some(Octets::Borrowed(applied)),
                None => None,
            },
        }
    }

    #[must_use]
    pub fn der(&self) -> &[u8] {
        octets(&self.der)
    }

    #[must_use]
    pub fn rdns(&self) -> &[u8] {
        octets(&self.rdns)
    }

    #[must_use]
    pub fn subject(&self) -> &[u8] {
        octets(&self.subject)
    }

    #[must_use]
    pub fn applied(&self) -> Option<&[u8]> {
        match &self.applied {
            Some(applied) => Some(octets(applied)),
            None => None,
        }
    }

    fn name(&self) -> Name<'_> {
        Name {
            rdns: octets(&self.rdns),
            encoding: octets(&self.subject),
        }
    }

    fn anchor(&self) -> Result<TrustAnchor<'_>, Error> {
        let anchor = TrustAnchor::from_certificate(&Certificate::decode(octets(&self.der))?)?;
        let Some(applied) = &self.applied else {
            return Ok(anchor);
        };
        let applied = NameConstraints::decode(octets(applied))?;
        Ok(anchor.with_applied_constraints(applied))
    }
}

pub type Roots = RootStore<'static>;

pub struct RootStore<'a> {
    prepared: &'a [Root<'a>],
    list: Vec<Root<'a>>,
}

impl Default for RootStore<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> RootStore<'a> {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            prepared: &[],
            list: Vec::new(),
        }
    }

    #[must_use]
    pub const fn prepared(table: &'a [Root<'a>]) -> Self {
        Self {
            prepared: table,
            list: Vec::new(),
        }
    }

    pub fn add(&mut self, der: Vec<u8>) -> Result<(), Error> {
        let (rdns, subject, applied) = {
            let certificate = Certificate::decode(&der)?;
            TrustAnchor::from_certificate(&certificate)?;
            let applied = match applied_constraints(&certificate) {
                Some(constraints) => {
                    NameConstraints::decode(constraints)?;
                    Some(Octets::Borrowed(constraints))
                }
                None => None,
            };
            let name = certificate.tbs.subject;
            (name.rdns.to_vec(), name.encoding.to_vec(), applied)
        };
        self.list.push(Root {
            der: Octets::Owned(der),
            rdns: Octets::Owned(rdns),
            subject: Octets::Owned(subject),
            applied,
        });
        Ok(())
    }

    #[must_use]
    pub const fn prepared_roots(&self) -> &[Root<'a>] {
        self.prepared
    }

    #[must_use]
    pub fn added_roots(&self) -> &[Root<'a>] {
        &self.list
    }
}

struct Issuers<'a> {
    names: [Name<'a>; MAX_CERTIFICATES],
    len: usize,
}

struct Intermediates<'s, 'a>(&'s [&'a [u8]]);

impl<'a> Step<Issuers<'a>> for Intermediates<'_, 'a> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `note_issuer` proves every index in range"
    )]
    fn at(&self, i: usize, issuers: &mut Issuers<'a>) -> Result<(), Error> {
        if let Ok(certificate) = Certificate::decode(self.0[i]) {
            issuers.names[issuers.len] = certificate.tbs.issuer;
            issuers.len += 1;
        }
        Ok(())
    }
}

struct Named<'s, 'a, 'b> {
    issuers: &'s Issuers<'a>,
    subject: Name<'b>,
}

impl Test for Named<'_, '_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `named_spec` proves every index in range"
    )]
    fn at(&self, i: usize) -> bool {
        self.subject.matches(&self.issuers.names[i])
    }
}

struct Reach<'r, 's, 'a> {
    trusted: &'r [Root<'r>],
    issuers: &'s Issuers<'a>,
}

impl<'r> Step<Vec<TrustAnchor<'r>>> for Reach<'r, '_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `reach_step` proves every index in range"
    )]
    fn at(&self, i: usize, anchors: &mut Vec<TrustAnchor<'r>>) -> Result<(), Error> {
        let root = &self.trusted[i];
        let named = Named {
            issuers: self.issuers,
            subject: root.name(),
        };
        if position(&named, self.issuers.len).is_some() {
            anchors.push(root.anchor()?);
        }
        Ok(())
    }
}

impl ServerVerifier for RootStore<'_> {
    fn verify_chain<V: Verifier + ?Sized>(
        &self,
        verifier: &V,
        end_entity: &[u8],
        intermediates: &[&[u8]],
        server: ReferenceId<'_>,
        now: DateTime,
    ) -> Result<(), Error> {
        if intermediates.len() >= MAX_CERTIFICATES {
            return Err(Error::PathBudget);
        }
        let certificate = Certificate::decode(end_entity)?;
        let mut issuers = Issuers {
            names: [certificate.tbs.issuer; MAX_CERTIFICATES],
            len: 1,
        };
        each(
            &Intermediates(intermediates),
            0,
            intermediates.len(),
            &mut issuers,
        )?;
        let mut anchors = Vec::new();
        let prepared = Reach {
            trusted: self.prepared,
            issuers: &issuers,
        };
        each(&prepared, 0, self.prepared.len(), &mut anchors)?;
        let added = Reach {
            trusted: &self.list,
            issuers: &issuers,
        };
        each(&added, 0, self.list.len(), &mut anchors)?;
        verify_server(verifier, &anchors, end_entity, intermediates, now, server)
    }
}
