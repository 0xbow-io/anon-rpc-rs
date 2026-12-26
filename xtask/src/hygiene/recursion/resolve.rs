use std::collections::{BTreeMap, BTreeSet};

use super::call_graph::{Call, Function, Imports};

const IMPORT_HOPS_MAX: u32 = 8;

pub(crate) struct Index<'a> {
    functions: &'a [Function],
    imports: &'a BTreeMap<Vec<String>, Imports>,
    free: BTreeMap<(&'a [String], &'a str), Vec<usize>>,
    inherent: BTreeMap<(&'a str, &'a str), Vec<usize>>,
    traits: BTreeMap<(&'a str, &'a str), Vec<usize>>,
    known_modules: BTreeSet<&'a [String]>,
}

impl<'a> Index<'a> {
    pub(crate) fn new(
        functions: &'a [Function],
        imports: &'a BTreeMap<Vec<String>, Imports>,
    ) -> Self {
        let mut index = Self {
            functions,
            imports,
            free: BTreeMap::new(),
            inherent: BTreeMap::new(),
            traits: BTreeMap::new(),
            known_modules: functions
                .iter()
                .map(|function| function.module.as_slice())
                .chain(imports.keys().map(Vec::as_slice))
                .collect(),
        };
        for (position, function) in functions.iter().enumerate() {
            let name = function.name.as_str();
            match (&function.owner, &function.trait_name) {
                (None, _) => index
                    .free
                    .entry((function.module.as_slice(), name))
                    .or_default()
                    .push(position),
                (Some(owner), None) => index
                    .inherent
                    .entry((owner.as_str(), name))
                    .or_default()
                    .push(position),
                (Some(_), Some(_)) if function.generic_trait => {}
                (Some(owner), Some(_)) => index
                    .traits
                    .entry((owner.as_str(), name))
                    .or_default()
                    .push(position),
            }
        }
        index
    }

    pub(crate) fn edges(&self) -> Vec<Vec<usize>> {
        self.functions
            .iter()
            .enumerate()
            .map(|(position, function)| {
                let mut targets = function
                    .calls
                    .iter()
                    .flat_map(|call| self.resolve(function, call))
                    .collect::<Vec<_>>();
                if function.trait_name.is_some() && function.trait_name != function.owner {
                    targets.retain(|target| *target != position);
                }
                targets.sort_unstable();
                targets.dedup();
                targets
            })
            .collect()
    }

    fn resolve(&self, caller: &Function, call: &Call) -> Vec<usize> {
        match call {
            Call::Path(segments) => self.resolve_path(&caller.module, caller, segments, 0),
            Call::SelfMethod(name) => caller
                .owner
                .as_deref()
                .map_or_else(Vec::new, |owner| self.methods(owner, name)),
            Call::LocalMethod { method, .. } if !caller.generic_owner => caller
                .owner
                .as_deref()
                .map_or_else(Vec::new, |owner| self.methods(owner, method)),
            Call::LocalMethod { .. } => Vec::new(),
        }
    }

    fn methods(&self, owner: &str, name: &str) -> Vec<usize> {
        self.inherent
            .get(&(owner, name))
            .or_else(|| self.traits.get(&(owner, name)))
            .cloned()
            .unwrap_or_default()
    }

    fn resolve_path(
        &self,
        module: &[String],
        caller: &Function,
        segments: &[String],
        hops: u32,
    ) -> Vec<usize> {
        let Some((name, qualifier)) = segments.split_last() else {
            return Vec::new();
        };
        match qualifier.last().map(String::as_str) {
            None => self.resolve_name(module, name, hops),
            Some("Self") => caller
                .owner
                .as_deref()
                .map_or_else(Vec::new, |owner| self.methods(owner, name)),
            Some(type_name) if type_name.starts_with(char::is_uppercase) => {
                self.type_methods(module, qualifier, name, hops)
            }
            Some(_) => self
                .modules(module, qualifier, hops)
                .iter()
                .flat_map(|target| self.resolve_name(target, name, hops))
                .collect(),
        }
    }

    fn type_methods(
        &self,
        module: &[String],
        qualifier: &[String],
        name: &str,
        hops: u32,
    ) -> Vec<usize> {
        let Some((type_name, prefix)) = qualifier.split_last() else {
            return Vec::new();
        };
        let imported = self
            .imports
            .get(module)
            .and_then(|imports| imports.names.get(type_name));
        let (owner, prefix) = match (prefix.is_empty(), imported) {
            (true, Some(path)) => match path.split_last() {
                Some((owner, prefix)) => (owner.as_str(), prefix),
                None => return Vec::new(),
            },
            _ => (type_name.as_str(), prefix),
        };
        let mut found = self.methods(owner, name);
        if !prefix.is_empty() {
            let scopes = self
                .modules(module, prefix, hops)
                .into_iter()
                .filter(|scope| self.known_modules.contains(scope.as_slice()))
                .collect::<Vec<_>>();
            if scopes.is_empty() {
                return Vec::new();
            }
            let in_scope = found
                .iter()
                .copied()
                .filter(|position| {
                    scopes.iter().any(|scope| {
                        self.functions
                            .get(*position)
                            .is_some_and(|function| function.module.starts_with(scope))
                    })
                })
                .collect::<Vec<_>>();
            if !in_scope.is_empty() {
                found = in_scope;
            }
        }
        found
    }

    fn resolve_name(&self, module: &[String], name: &str, hops: u32) -> Vec<usize> {
        let mut frames = match self.enter(module, name, hops) {
            Step::Done(found) => return found,
            Step::Descend(frame) => vec![frame],
        };
        let mut returned = Vec::new();
        // Bound: a child frame sits one import hop deeper and a frame at IMPORT_HOPS_MAX has
        // none, so the stack stays shallow, and each frame visits its finite targets once.
        while let Some(frame) = frames.last_mut() {
            frame.reached.append(&mut returned);
            if let Some(target) = frame.targets.get(frame.next).cloned() {
                frame.next += 1;
                let (name, hops) = (frame.target_name.clone(), frame.hops + 1);
                match self.enter(&target, &name, hops) {
                    Step::Done(found) => returned = found,
                    Step::Descend(child) => frames.push(child),
                }
                continue;
            }
            let Some(done) = frames.pop() else {
                break;
            };
            returned = if done.reached.is_empty() {
                self.globbed(&done.module, &done.name, done.hops)
            } else {
                done.reached
            };
        }
        returned
    }

    fn enter(&self, module: &[String], name: &str, hops: u32) -> Step {
        if let Some(found) = self.free.get(&(module, name)) {
            return Step::Done(found.clone());
        }
        if hops >= IMPORT_HOPS_MAX {
            return Step::Done(Vec::new());
        }
        let Some(imports) = self.imports.get(module) else {
            return Step::Done(Vec::new());
        };
        let Some((target_name, qualifier)) =
            imports.names.get(name).and_then(|path| path.split_last())
        else {
            return Step::Done(self.globbed(module, name, hops));
        };
        Step::Descend(Frame {
            module: module.to_vec(),
            name: name.to_owned(),
            hops,
            target_name: target_name.clone(),
            targets: self.modules(module, qualifier, hops + 1),
            next: 0,
            reached: Vec::new(),
        })
    }

    fn globbed(&self, module: &[String], name: &str, hops: u32) -> Vec<usize> {
        let Some(imports) = self.imports.get(module) else {
            return Vec::new();
        };
        imports
            .globs
            .iter()
            .filter(|glob| {
                glob.last()
                    .is_none_or(|segment| !segment.starts_with(char::is_uppercase))
            })
            .flat_map(|glob| self.modules(module, glob, hops + 1))
            .flat_map(|target| {
                self.free
                    .get(&(target.as_slice(), name))
                    .cloned()
                    .unwrap_or_default()
            })
            .collect()
    }

    fn modules(&self, module: &[String], qualifier: &[String], hops: u32) -> Vec<Vec<String>> {
        let mut candidates = Vec::new();
        let mut pending = Some((qualifier.to_vec(), hops));
        // Bound: each pass queues at most one qualifier, one import hop deeper, and none at
        // IMPORT_HOPS_MAX.
        while let Some((qualifier, hops)) = pending.take() {
            let Some((first, rest)) = qualifier.split_first() else {
                candidates.push(module.to_vec());
                continue;
            };
            match first.as_str() {
                "crate" => candidates.push(rest.to_vec()),
                "self" => candidates.push([module, rest].concat()),
                "super" => candidates.push(above(module, rest)),
                _ => {
                    candidates.push([module, qualifier.as_slice()].concat());
                    if hops < IMPORT_HOPS_MAX
                        && let Some(path) = self
                            .imports
                            .get(module)
                            .and_then(|imports| imports.names.get(first))
                    {
                        pending = Some(([path.as_slice(), rest].concat(), hops + 1));
                    }
                }
            }
        }
        candidates
    }
}

enum Step {
    Done(Vec<usize>),
    Descend(Frame),
}

struct Frame {
    module: Vec<String>,
    name: String,
    hops: u32,
    target_name: String,
    targets: Vec<Vec<String>>,
    next: usize,
    reached: Vec<usize>,
}

fn above(module: &[String], rest: &[String]) -> Vec<String> {
    let mut base = module.to_vec();
    base.pop();
    let mut rest = rest;
    // Bound: each pass drops one segment from `rest`.
    while let Some((segment, tail)) = rest.split_first()
        && segment == "super"
    {
        base.pop();
        rest = tail;
    }
    [base.as_slice(), rest].concat()
}
