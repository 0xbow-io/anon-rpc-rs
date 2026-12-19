use crate::der::{self, DerError};
use crate::error::Error;
use crate::reader::{Element, Elements, Reader};

pub trait Component<'a, S> {
    fn read(&self, r: &mut Reader<'a>, count: usize, state: &mut S) -> Result<(), Error>;
}

pub fn components<'a, S, T: Component<'a, S>>(
    contents: &'a [u8],
    component: &T,
    state: &mut S,
) -> Result<usize, Error> {
    let mut r = Reader::new(contents);
    let mut count = 0;
    // Bound: MAX_ELEMENTS components.
    while !r.is_empty() {
        if count == der::MAX_ELEMENTS {
            return Err(Error::Der(DerError::TooManyElements));
        }
        component.read(&mut r, count, state)?;
        count += 1;
    }
    Ok(count)
}

pub fn holds_contents(contents: &[u8], value: &[u8]) -> bool {
    let mut list = Elements::of(contents);
    // Bound: a list that decoded holds at most MAX_ELEMENTS elements.
    while let Some(e) = list.read() {
        if e.contents == value {
            return true;
        }
    }
    false
}

pub trait Test {
    fn at(&self, i: usize) -> bool;
}

pub fn position<T: Test>(test: &T, count: usize) -> Option<usize> {
    let mut i = 0;
    // Bound: one pass over `count` items.
    while i < count {
        if test.at(i) {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub fn count<T: Test>(test: &T, count: usize) -> usize {
    let mut n = 0;
    let mut i = 0;
    // Bound: one pass over `count` items.
    while i < count {
        if test.at(i) {
            n += 1;
        }
        i += 1;
    }
    n
}

pub trait Step<S> {
    fn at(&self, i: usize, state: &mut S) -> Result<(), Error>;
}

pub fn each<S, T: Step<S>>(
    step: &T,
    from: usize,
    count: usize,
    state: &mut S,
) -> Result<(), Error> {
    let mut i = from;
    // Bound: one pass over `count` items.
    while i < count {
        step.at(i, state)?;
        i += 1;
    }
    Ok(())
}

pub trait ElementTest {
    fn holds(&self, e: &Element<'_>) -> Result<bool, Error>;
}

pub fn any_element<T: ElementTest>(contents: &[u8], test: &T) -> Result<bool, Error> {
    let mut list = Elements::of(contents);
    // Bound: a list that decoded holds at most MAX_ELEMENTS elements.
    while let Some(e) = list.read() {
        if test.holds(&e)? {
            return Ok(true);
        }
    }
    Ok(false)
}

pub trait ElementStep<'a, S> {
    fn element(&self, e: &Element<'a>, state: &mut S) -> Result<(), Error>;
}

pub fn each_element<'a, S, T: ElementStep<'a, S>>(
    contents: &'a [u8],
    step: &T,
    state: &mut S,
) -> Result<(), Error> {
    let mut list = Elements::of(contents);
    // Bound: a list that decoded holds at most MAX_ELEMENTS elements.
    while let Some(e) = list.read() {
        step.element(&e, state)?;
    }
    Ok(())
}
