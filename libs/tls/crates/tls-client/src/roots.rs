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

struct Root {
    der: Vec<u8>,
    rdns: Vec<u8>,
    subject: Vec<u8>,
    applied: Option<Vec<u8>>,
}

impl Root {
    fn name(&self) -> Name<'_> {
        Name {
            rdns: &self.rdns,
            encoding: &self.subject,
        }
    }

    fn anchor(&self) -> Result<TrustAnchor<'_>, Error> {
        let anchor = TrustAnchor::from_certificate(&Certificate::decode(&self.der)?)?;
        let Some(applied) = &self.applied else {
            return Ok(anchor);
        };
        let applied = NameConstraints::decode(applied)?;
        Ok(anchor.with_applied_constraints(applied))
    }
}

#[derive(Default)]
pub struct Roots {
    list: Vec<Root>,
}

impl Roots {
    #[must_use]
    pub const fn new() -> Self {
        Self { list: Vec::new() }
    }

    pub fn add(&mut self, der: Vec<u8>) -> Result<(), Error> {
        let (rdns, subject, applied) = {
            let certificate = Certificate::decode(&der)?;
            TrustAnchor::from_certificate(&certificate)?;
            let applied = match applied_constraints(&certificate) {
                Some(constraints) => {
                    NameConstraints::decode(constraints)?;
                    Some(constraints.to_vec())
                }
                None => None,
            };
            let name = certificate.tbs.subject;
            (name.rdns.to_vec(), name.encoding.to_vec(), applied)
        };
        self.list.push(Root {
            der,
            rdns,
            subject,
            applied,
        });
        Ok(())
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
    trusted: &'r [Root],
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

impl ServerVerifier for Roots {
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
        let reach = Reach {
            trusted: &self.list,
            issuers: &issuers,
        };
        let mut anchors = Vec::new();
        each(&reach, 0, self.list.len(), &mut anchors)?;
        verify_server(verifier, &anchors, end_entity, intermediates, now, server)
    }
}
