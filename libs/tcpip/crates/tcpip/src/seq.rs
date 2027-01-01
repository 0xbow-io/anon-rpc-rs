#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Seq(pub u32);

impl Seq {
    #[inline]
    #[must_use]
    pub const fn add(self, count: u32) -> Seq {
        Seq(self.0.wrapping_add(count))
    }

    #[inline]
    #[must_use]
    pub const fn sub(self, count: u32) -> Seq {
        Seq(self.0.wrapping_sub(count))
    }

    #[inline]
    pub const fn since(self, start: Seq) -> u32 {
        self.0.wrapping_sub(start.0)
    }

    #[inline]
    pub const fn lt(self, other: Seq) -> bool {
        self.0.wrapping_sub(other.0) >= 0x8000_0000
    }

    #[inline]
    pub const fn le(self, other: Seq) -> bool {
        self.0 == other.0 || self.lt(other)
    }

    #[inline]
    pub const fn gt(self, other: Seq) -> bool {
        other.lt(self)
    }

    #[inline]
    pub const fn ge(self, other: Seq) -> bool {
        other.le(self)
    }

    #[inline]
    pub const fn within(self, start: Seq, length: u32) -> bool {
        self.since(start) < length
    }

    #[inline]
    #[must_use]
    pub const fn max(self, other: Seq) -> Seq {
        if self.lt(other) { other } else { self }
    }

    #[inline]
    #[must_use]
    pub const fn min(self, other: Seq) -> Seq {
        if self.lt(other) { self } else { other }
    }
}
